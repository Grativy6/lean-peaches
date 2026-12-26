"""Compare mark assignments and reader behavior on every three-part record."""
from pathlib import Path
from tempfile import TemporaryDirectory
import shutil
from itertools import product
from verify import run, require, digest, LEAN, ROCQ, ROOT, PINS, OLD, OLDER, OLDP, PPR
from check import native, marks, dictionary, readouts


def render(xs,lean,wrong):
    sep=', ' if lean else '; '
    out=['import Palette','open RunNames Lamp Lamp.Stage Palette'] if lean else [
        'From Stdlib Require Import List.', 'Import ListNotations.', 'Require Import RunNames Lamp Palette.']
    for j,stages in enumerate(xs):
        row='['+sep.join(('fresh','once','spent')[s] for s in stages)+']'
        old,tag=marks('C',stages)
        expected=[tag,tag%8,old.bit_count()%2,marks('L',stages)[1]//8]
        if wrong:expected[0]+=1
        terms=[f'Assign 3 {row}',f'field {row}',f'choose (Visits {row}) 1 0',f'choose (Light {row}) 1 0']
        for i,k in enumerate(stages):
            terms.append('choose (oldBit '+('fresh','once','spent')[k]+') 1 0')
            expected.append((old>>i)&1)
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
        print('REJECT wrong first label' if wrong else 'PASS exact assignment queries',p.name,digest(p))

if __name__=='__main__':
    xs=list(product(range(3),repeat=3))
    print(len(xs),'legal three-part states, each mark, packed payload, both parities and legacy bits.')
    native([r for kind in 'CL' for r in readouts(kind,3,dictionary(kind,3))])
    for lean in [True,False]:
        with TemporaryDirectory() as td:prove(xs,lean,Path(td))
