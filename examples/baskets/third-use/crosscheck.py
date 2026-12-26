"""All 27 packed states on three keys, every next request and refusal, two kernels and Rust."""
from itertools import product
from tempfile import TemporaryDirectory
from pathlib import Path
import shutil
from verify import run,require,digest,LEAN,ROCQ,ROOT,PINS,OLD,OLDER,OLDP,PPR
from check import oracle,native


def cases():
    for counts in product(range(3),repeat=3):
        firsts=tuple(i for i,v in enumerate(counts) for _ in range(v))
        for j in range(3):
            yield firsts+(j,)


def render(xs,lean,wrong):
    sep=', ' if lean else '; '
    out=['import Quota','open RunNames Printer Quota'] if lean else [
        'From Stdlib Require Import List.', 'Import ListNotations.', 'Require Import RunNames Printer Quota.']
    for j,tape in enumerate(xs):
        before=tape[:-1]
        x=tape[-1]
        row='['+sep.join(map(str,reversed(before)))+']'
        state='(printOn 0 (Advance 3 2) '+row+')'
        obs,packed,old,spent=oracle(tape)
        terms=[f'choose (Allow 2 {state} {x}) (asN (UsedBit {state} {x})) 2',
               f'Advance 3 2 {state} {x}', f'OldBits 3 {row}']
        expected=[2 if obs[-1]=='X' else int(obs[-1]),packed,oracle(before)[2]]
        require(expected[2]<8 and old<8 and spent<8,'parity width')
        if wrong:expected[0]=1
        left='['+sep.join(terms)+']'
        label='['+sep.join(map(str,expected))+']'
        out.append((f'example : {left} = {label} := rfl' if lean else
                    f'Example case_{j} : {left} = {label}. Proof. reflexivity. Qed.'))
        if wrong:break
    return '\n'.join(out)+'\n'


def prove(xs,lean,d):
    if lean:
        shutil.copyfile(ROOT/'lean/lean-toolchain',d/'lean-toolchain')
        for name in [*PINS,LEAN.stem]:
            p=LEAN if name==LEAN.stem else ROOT/'lean/pinned'/(name+'.lean')
            if name in PINS:require(digest(p)==PINS[name],name)
            shutil.copyfile(p,d/p.name)
            run(d,'lean','-j2','-DwarningAsError=true','-o',name+'.olean',p.name)
        cmd=['lean','-j2','-DwarningAsError=true','Grid.lean']
    else:
        require(digest(OLD)==OLDER and digest(OLDP)==PPR,'Rocq inputs')
        for p in (OLD,OLDP,ROCQ):
            shutil.copyfile(p,d/p.name)
            run(d,'rocq','c','-q',p.name)
        cmd=['rocq','c','-q','Grid.v']
    for wrong in [False,True]:
        p=d/cmd[-1]
        p.write_text(render(xs,lean,wrong),encoding='utf8',newline='\n')
        msg=run(d,*cmd,error=wrong)
        if wrong:require(('Grid.lean:3:' if lean else 'Grid.v", line 4,') in msg,msg[:400])
        print('REJECT wrong first label' if wrong else 'PASS exact gate queries',p.name,digest(p))

if __name__=='__main__':
    xs=list(cases())
    print(len(xs),'streams,',len(xs)*3,'outputs per kernel. Each fixture checks the response and state against Rust and also computes prior parity.')
    native(xs)
    for lean in [True,False]:
        with TemporaryDirectory() as td:prove(xs,lean,Path(td))
