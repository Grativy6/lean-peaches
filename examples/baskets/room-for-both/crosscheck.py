"""Reduce the switched plan on every input through three terms."""
from tempfile import TemporaryDirectory
from pathlib import Path
import shutil
from verify import run, require, digest, LEAN, ROCQ, ROOT, PINS, OLD, OLDER, EXTRA
from check import batch,oracle,native


def render(xs,lean,wrong):
    out=['import Balance','open RunNames Printer Overlap Balance'] if lean else [
        'From Stdlib Require Import Arith.', 'Require Import RunNames Printer Overlap Balance.', 'Open Scope nat_scope.']
    for j,(n,a,b,k) in enumerate(xs):
        switched=oracle(n,a,b,k)
        flag=switched[-1]
        wire=int(switched[::-1],2)
        tests=[(f'depth (Exchange {k} {n-k})',n+1),
               (f'path (Exchange {k} {n-k}) (digit {a}) (digit {b})',wire),
               (f'asN (outcome (Exchange {k} {n-k}) (digit {a}) (digit {b}))',int(flag))]
        if wrong:tests=[(tests[1][0],wire^1)]
        for i,(left,right) in enumerate(tests):
            out.append((f'example : {left} = {right} := rfl' if lean else
                        f'Example case_{j}_{i} : {left} = {right}. Proof. reflexivity. Qed.'))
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
        print('REJECT wrong first label' if wrong else 'PASS exact transcript queries',p.name,digest(p))

if __name__=='__main__':
    xs=[q for n in range(4) for k in range(n+1) for q in batch(n,k)]
    print(len(xs),'list pairs. Each switched plan checks depth, low-first path and output.')
    native(xs)
    for lean in [True,False]:
        with TemporaryDirectory() as td:prove(xs,lean,Path(td))
