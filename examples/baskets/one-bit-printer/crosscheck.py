"""Translate finite literal histories to both languages. Lean and Rocq compute
the labels by reducing the exact constructive machine used in the upper bound."""
from pathlib import Path
import re,shutil
from tempfile import TemporaryDirectory
from verify import run,require,digest,LEAN,ROCQ,ROOT,PINS,OLD,OLDER
from check import histories,rust

def schedules():
    return list(histories(3))+[(3,1,0,3,2),(2,2,1,0,0,1,3),(0,0,3,3,2,1,1,2)]

def render(xs,lean,wrong):
    sep=', ' if lean else '; '
    out=['import Printer','open Printer'] if lean else [
        'From Stdlib Require Import List.', 'Import ListNotations.', 'Require Import Printer.']
    for j,tape in enumerate(xs):
        row=[]
        for t,i in enumerate(tape):
            # The machine keeps the most recent document at the head.
            prefix='['+sep.join(map(str,reversed(tape[:t])))+']'
            row.append(f'digit (printOn 0 (Switch 4) {prefix}) {i}')
        left='['+sep.join(row)+']'
        labels=['true' if tape[:t].count(i) else 'false' for t,i in enumerate(tape)]
        if wrong:labels[0]='true'
        label='['+sep.join(labels)+']'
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
        print('REJECT wrong first label' if wrong else 'PASS exact print tape',p.name,digest(p))

if __name__=='__main__':
    xs=schedules()
    print(len(xs),'streams,',sum(map(len,xs)),'individual receipt bits per reader.')
    rust(xs)
    for lean in [True,False]:
        with TemporaryDirectory() as td:prove(xs,lean,Path(td))
