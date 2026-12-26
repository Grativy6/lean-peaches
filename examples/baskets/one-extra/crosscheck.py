"""Reduce all 13 four-office scores and every local mark directly in each prover."""
from tempfile import TemporaryDirectory
from pathlib import Path
import shutil
from verify import run,require,digest,LEAN,ROCQ,ROOT,PINS,OLD,OLDER,EXTRA
from check import make,faults,native


def render(xs,lean,wrong):
    out=['import FirstExtra','open RunNames Isolated FirstExtra'] if lean else [
        'From Stdlib Require Import Arith.', 'Require Import RunNames Isolated FirstExtra.', 'Open Scope nat_scope.']
    def emit(term,value):
        j=len(out)
        out.append((f'example : {term} = {value} := rfl' if lean else
                    f'Example case_{j} : {term} = {value}. Proof. reflexivity. Qed.'))
    for p,r,q in xs:
        rows=make(p,r,q)
        emit(f'Score {p} {r} (Layout {p} {r} {q})',len(faults(rows))+int(wrong))
        if wrong:break
        for desk,line in enumerate(rows):
            for j,tag in enumerate(line):
                emit(f'Layout {p} {r} {q} {desk} {j}',tag)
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
        print('REJECT wrong first label' if wrong else 'PASS exact layouts and scores',p.name,digest(p))

if __name__=='__main__':
    xs=[(4,9,q) for q in range(13)]+[(3,2,0),(3,3,0),(3,6,6),(5,4,5)]
    print('Scores',len(xs),'position queries',sum(p*r for p,r,q in xs))
    native(xs)
    for lean in [True,False]:
        with TemporaryDirectory() as td:prove(xs,lean,Path(td))
