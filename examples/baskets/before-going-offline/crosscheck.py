"""Read all 220 four-office plans in both directions in each language."""
from tempfile import TemporaryDirectory
from pathlib import Path
import shutil
from verify import run,require,digest,LEAN,ROCQ,ROOT,PINS,OLD,OLDER
from check import plans,grid,native


def render(xs,lean,wrong):
    out=['import Grants','open RunNames Grants'] if lean else [
        'From Stdlib Require Import List.', 'Import ListNotations.', 'Require Import RunNames Grants.']
    sep=', ' if lean else '; '
    for i,row in enumerate(xs):
        expected=list(row)
        if wrong:expected[0]+=1
        literal='['+sep.join(map(str,expected))+']'
        if lean:
            dec='grant,ways,bump' if i else 'grant,ways'
            enc='rankOf,ways' if i else 'rankOf'
            out.append(f'example : grant 3 9 {i} = {literal} := by simp [{dec}]')
            if not wrong:out.append(f'example : rankOf 3 9 {literal} = {i} := by simp [{enc}]')
        else:
            out.append(f'Example decode_{i} : grant 3 9 {i} = {literal}. Proof. reflexivity. Qed.')
            if not wrong:out.append(f'Example encode_{i} : rankOf 3 9 {literal} = {i}. Proof. reflexivity. Qed.')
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
        print('REJECT wrong first label' if wrong else 'PASS exact plans and ranks',p.name,digest(p))

if __name__=='__main__':
    native(list(grid([(4,9)])))
    for lean in [True,False]:
        with TemporaryDirectory() as td:prove(list(plans(4,9)),lean,Path(td))
