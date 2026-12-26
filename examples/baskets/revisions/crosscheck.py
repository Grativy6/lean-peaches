"""Two kernels and a Rust reader take the same schedules. No serialization of brands."""
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
import shutil
from verify import LEAN, ROCQ, ROOT, PINS, OLD, OLDER, digest, require, run
from check import marks, minimum, rust


def observations():
    for n in range(1,5):
        for xs in product((0,1),repeat=n):
            for d in sorted({0,n-1}):
                yield xs,d,minimum(xs,d)
    for j in range(1,17):
        yield tuple(17 if i in {0,j} else i+20 for i in range(17)),16,2
    yield (17,42,17),2,2
    yield (17,17,17),1,2
    yield (17,17,42,17,17,42,17,17),2,2


def formula(xs):
    q=str(xs[-1]) if len(xs)>1 else f'choose (sameN i 0) {xs[-1]} {xs[-1]}'
    for i in reversed(range(len(xs)-1)):
        q=f'choose (sameN i {i}) {xs[i]} ({q})'
    return '(fun i => '+q+')'


def render(lean,wrong=False):
    if lean:lines=['import LaterOffer','open RunNames LaterOffer']
    else:lines=['From Stdlib Require Import List.', 'Import ListNotations.', 'Require Import RunNames LaterOffer.']
    sep=', ' if lean else '; '
    for j,(xs,d,k) in enumerate(observations()):
        f=formula(xs)
        terms=[f'Stamp {k} {f} {i}' for i in range(len(xs))]
        values=marks(xs,d,k).split()
        require('X' not in values,'invalid stream')
        if wrong:values[0]='1' if values[0]=='0' else '0'
        goal='['+sep.join(terms)+'] = ['+sep.join(values)+']'
        lines.append('example : '+goal+' := rfl' if lean else
                     f'Example row_{j} : '+goal+'. Proof. reflexivity. Qed.')
        if wrong:break
    return '\n'.join(lines)+'\n'


def test(lean,d):
    if lean:
        shutil.copyfile(ROOT/'lean/lean-toolchain',d/'lean-toolchain')
        for name in [*PINS,LEAN.stem]:
            p=LEAN if name==LEAN.stem else ROOT/'lean/pinned'/(name+'.lean')
            if name in PINS:require(digest(p)==PINS[name],name)
            shutil.copyfile(p,d/p.name)
            run(d,'lean','-j2','-DwarningAsError=true','-o',name+'.olean',p.name)
        cmd=['lean','-j2','-DwarningAsError=true','Grid.lean']
    else:
        require(digest(OLD)==OLDER,'Rocq input')
        for p in (OLD,ROCQ):
            shutil.copyfile(p,d/p.name)
            run(d,'rocq','c','-q',p.name)
        cmd=['rocq','c','-q','Grid.v']
    for wrong in [False,True]:
        p=d/cmd[-1]
        p.write_bytes(render(lean,wrong).encode())
        msg=run(d,*cmd,error=wrong)
        if wrong:require(('Grid.lean:3:' if lean else 'Grid.v", line 4,') in msg,msg[:400])
        print('REJECT wrong first slot' if wrong else 'PASS known labels',p.name,digest(p))


if __name__=='__main__':
    rows=list(observations())
    print(len(rows),'streams,',sum(len(x) for x,_,_ in rows),'issued labels per reader.')
    rust([' '.join(map(str,(d,k,*x))) for x,d,k in rows],[marks(x,d,k) for x,d,k in rows])
    for lean in (True,False):
        with TemporaryDirectory() as td:test(lean,Path(td))
