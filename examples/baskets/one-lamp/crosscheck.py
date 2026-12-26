"""Three-key encodings. Check the Rust reader on both lamp settings for every valid register."""
from tempfile import TemporaryDirectory
from pathlib import Path
import shutil
from verify import run,require,digest,LEAN,ROCQ,ROOT,PINS,OLD,OLDER
from check import light,native,pack,table,observe


def render(xs,lean,wrong):
    sep=', ' if lean else '; '
    out=['import Lamp','open Lamp Lamp.Stage RunNames'] if lean else [
        'From Stdlib Require Import List.', 'Import ListNotations.', 'Require Import RunNames Lamp.']
    for j,stages in enumerate(xs):
        row='['+sep.join(('fresh','once','spent')[s] for s in stages)+']'
        values=[light(stages),sum(stages)%2]
        terms=[f'Light {row}',f'Visits {row}']
        old,spent=pack(stages)
        for i,s in enumerate(stages):
            terms += [f'{f} {("fresh","once","spent")[s]}' for f in ('oldBit','spentBit')]
            values += [(old>>i)&1,(spent>>i)&1]
        if wrong:values[0]^=1
        left='['+sep.join(terms)+']'
        label='['+sep.join(('off','lit')[v] for v in values)+']'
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
        require(digest(OLD)==OLDER,'Rocq inputs')
        for p in (OLD,ROCQ):
            shutil.copyfile(p,d/p.name)
            run(d,'rocq','c','-q',p.name)
        cmd=['rocq','c','-q','Grid.v']
    for wrong in [False,True]:
        p=d/cmd[-1]
        p.write_text(render(xs,lean,wrong),encoding='utf8',newline='\n')
        msg=run(d,*cmd,error=wrong)
        if wrong:require(('Grid.lean:3:' if lean else 'Grid.v", line 4,') in msg,msg[:400])
        print('REJECT wrong first label' if wrong else 'PASS exact lamp queries',p.name,digest(p))

if __name__=='__main__':
    xs=table(3)
    expected=[]
    for row in xs:
        for flag in (0,1):
            query=3,*pack(row),flag
            require((observe(*query)=='consistent')==(light(row)==flag),'oracle mismatch')
            expected.append(query)
    print(len(xs),'three-key registers. Verify each field, light and visits in both provers.')
    native(expected)
    for lean in [True,False]:
        with TemporaryDirectory() as td:prove(xs,lean,Path(td))
