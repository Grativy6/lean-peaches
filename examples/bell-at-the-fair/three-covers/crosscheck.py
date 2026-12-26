"""Test closed outputs by reflexivity, including the earlier wrong-pair control."""
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
import re
import shutil
from verify import LEAN, ROCQ, ROOT, PINS, PREVIOUS, PIN_ROCQ, digest, require, run


def cases():
    # First entry is the distinctive wrong-question control.
    for h,s,u,v in product((2,0,1), (0,1), (0,1), (1,0)):
        terms,expected=[],[]
        for a,b in product(range(2),repeat=2):
            observed=[a,b,(s+a+b)%2]
            observed.pop(h)
            terms.append(f'Matches {h} {s} {u} {v} {a} {b}')
            expected.append(int(observed==[u,v]))
        yield f'pair_{h}_{s}_{u}_{v}',terms,expected
    for d in range(2,9):
        m=2*d+1
        full=set(range(m))
        masks=[full-{2*i+1,2*i+2} for i in range(d)]
        for i,p in enumerate(masks):
            terms=[f'Width {m} (Weave {d} {i})']
            expected=[len(p)]
            for j in range(m):
                terms.append(f'asN (Weave {d} {i} {j})')
                expected.append(int(j in p))
            yield f'cloth_{d}_{i}',terms,expected
        for h in range(d+1):
            left=full.intersection(*(mask for i,mask in enumerate(masks) if i!=h))
            terms=[f'asN (Keep {d} (Weave {d}) {h} {j})' for j in range(m)]
            yield f'view_{d}_{h}',terms,[int(j in left) for j in range(m)]


def source(lean, wrong):
    if lean:
        lines=['import ThreeCovers','open TwoCovers ThreeCovers']
    else:
        lines=['From Stdlib Require Import List.', 'Import ListNotations.', 'Require Import TwoCovers ThreeCovers.']
    sep=', ' if lean else '; '
    for name,terms,xs in cases():
        if wrong:
            require(xs==[0,1,0,0],xs)
            xs=[0,0,0,1]
        sides='['+sep.join(terms)+'] = ['+sep.join(map(str,xs))+']'
        lines.append('example : '+sides+' := rfl' if lean else
                     'Example '+name+' : '+sides+'. Proof. reflexivity. Qed.')
        if wrong: break
    return '\n'.join(lines)+'\n'


def challenge(d, lean):
    if lean:
        shutil.copyfile(ROOT/'lean/lean-toolchain',d/'lean-toolchain')
        for name in (*PINS, 'ThreeCovers'):
            src = LEAN if name=='ThreeCovers' else ROOT/'lean/pinned'/(name+'.lean')
            if name in PINS:
                require(digest(src)==PINS[name], 'pinned source changed')
            shutil.copyfile(src,d/src.name)
            run(d,'lean','-j2','-DwarningAsError=true','-o',name+'.olean',src.name)
        cmd=['lean','-j2','Oracle.lean']
    else:
        require(digest(PREVIOUS)==PIN_ROCQ,'Rocq dependency changed')
        shutil.copyfile(PREVIOUS,d/PREVIOUS.name)
        run(d,'rocq','c','-q',PREVIOUS.name)
        shutil.copyfile(ROCQ,d/ROCQ.name)
        run(d,'rocq','c','-q',ROCQ.name)
        cmd=['rocq','c','-q','Oracle.v']
    for wrong in (False,True):
        file=d/cmd[-1]
        file.write_bytes(source(lean,wrong).encode())
        msg=run(d,*cmd,error=wrong)
        if wrong:
            require(re.search(r'Oracle\.lean:3:|Oracle\.v", line 4,',msg), msg[:450])
            print('REJECT',file.name,'same count with substituted witness')
        else:
            print('PASS',file.name, 'all rows by reflexivity',digest(file))


if __name__=='__main__':
    rows=list(cases())
    require(len(rows)==101,'expected 24 pair tests, 35 masks and 42 selected intersections')
    print(len(rows),'rows,',sum(len(xs) for _,_,xs in rows),'natural outputs per prover.')
    for which in (True,False):
        with TemporaryDirectory() as td:
            challenge(Path(td),which)
