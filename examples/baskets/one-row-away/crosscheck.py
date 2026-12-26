"""Reduce grants, distances and baseline arithmetic against Rust outputs."""
from tempfile import TemporaryDirectory
from pathlib import Path
import shutil
from verify import run,require,digest,LEAN,ROCQ,ROOT,PINS,OLD,OLDER,EXTRA
from census import ask,compile_reader
from check import request


def render(xs,lean,wrong):
    out=['import Fingerprint','open RunNames Retired CompleteTable Keep Roof Fingerprint'] if lean else [
        'From Stdlib Require Import List.', 'Import ListNotations.', 'Require Import RunNames Retired CompleteTable Keep Roof Fingerprint.']
    def view(i):
        t='empty'
        for k in range(5):
            if i>>k&1:t=f'(Join (Retired.singleton {k}) {t})'
        return t
    def emit(term,value):
        i=len(out)
        out.append((f'example : {term} = {value} := rfl' if lean else
                    f'Example case_{i} : {term} = {value}. Proof. reflexivity. Qed.'))
    for n,s,b,row in xs:
        mode='lit' if b else 'off'
        for i,x in enumerate(row):
            term=view(i)
            emit(f'Policy {n} {s} {mode} {term}',int(x)+int(wrong))
            if wrong:return '\n'.join(out)+'\n'
            emit(f'Alternating {n} {mode} {term}',(i.bit_count()+1-b)//2)
            emit(f'Dist {n} {term} (atIndex {s})',(i^(1<<s)).bit_count())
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
        for p in (OLD,*(ROOT/'rocq/pinned'/(k+'.v') for k in EXTRA),ROCQ):
            if p.stem in EXTRA:require(digest(p)==EXTRA[p.stem][0],p.name)
            shutil.copyfile(p,d/p.name)
            run(d,'rocq','c','-q',p.name)
        cmd=['rocq','c','-q','Grid.v']
    for wrong in [False,True]:
        p=d/cmd[-1]
        p.write_text(render(xs,lean,wrong),encoding='utf8',newline='\n')
        msg=run(d,*cmd,error=wrong)
        if wrong:require(('Grid.lean:3:' if lean else 'Grid.v", line 4,') in msg,msg[:400])
        print('REJECT wrong first label' if wrong else 'PASS grant from Rust, baseline and distance',p.name,digest(p))


if __name__=='__main__':
    queries=[(n,s,b) for n in range(2,6) for s in range(n) for b in (0,1)]
    xs=[]
    with TemporaryDirectory() as td:
        messages=[request(n,s,s,b) for n,s,b in queries]
        left,right=(ask(compile_reader(Path(td),'fingerprint.rs',opt),messages) for opt in (0,3))
        require(left==right,'two Rust builds')
        for (n,s,b),row in zip(queries,left,strict=True):
            require(len(row)==2**n and row.isdigit() and int(row[1<<s])==b,'grant table shape')
            xs.append((n,s,b,row))
    views=sum(len(row) for n,s,b,row in xs)
    print(len(xs),'representations,',views,'views,',3*views,'checks per language.')
    for lean in [True,False]:
        with TemporaryDirectory() as td:prove(xs,lean,Path(td))
