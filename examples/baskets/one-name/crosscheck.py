"""Check the 483 membership cells and 77 exact lookups on the shared dictionary."""
from tempfile import TemporaryDirectory
from pathlib import Path
import shutil
from verify import run,require,digest,LEAN,ROCQ,ROOT,PINS,OLD,OLDER
from check import ms,names,stamp,lookup,queries,native,validate


def render(xs,lean,wrong):
    sep=', ' if lean else '; '
    out=['import Scope','open RunNames Scope Scope.Shop'] if lean else [
        'From Stdlib Require Import List.', 'Import ListNotations.', 'Require Import RunNames Scope.']
    ids=['names','quotes','printer','quota','lamp','marks','last']
    cnt=0
    def emit(left,right):
        nonlocal cnt
        cnt+=1
        out.append((f'example : {left} = {right} := rfl' if lean else
                    f'Example case_{cnt} : {left} = {right}. Proof. reflexivity. Qed.'))
    for m,d,v in zip(ms,ids,stamp):
        emit('palette '+d,'0' if wrong else v)
        if wrong:break
        for i,name in enumerate(names):
            yes=i in m['names']
            emit(f'lookup {i} (catalog {d})','lit' if yes else 'off')
            if yes:
                require(lookup(stamp,name,v)==m['module']+'.'+name,'reader')
                emit(f'andB (lookup {i} (catalog {d})) (sameN (palette {d}) {v})','lit')
                goal=f'matchOnly catalog palette {i} {v} {d}'
                cnt+=1
                out.append((f'example : {goal} := by rfl' if lean else
                            f'Example case_{cnt} : {goal}. Proof. reflexivity. Qed.'))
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
        print('REJECT wrong first label' if wrong else 'PASS concrete scope queries',p.name,digest(p))

if __name__=='__main__':
    validate()
    native(list(queries()))
    for lean in [True,False]:
        with TemporaryDirectory() as td:prove(None,lean,Path(td))
