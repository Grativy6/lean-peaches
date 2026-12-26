"""Compare both extremal grants with all compatible assignments on small cubes."""
from tempfile import TemporaryDirectory
from pathlib import Path
import shutil
from verify import run,require,digest,LEAN,ROCQ,ROOT,PINS,OLD,OLDER,EXTRA
from check import sample,native,partial


def render(xs,lean,wrong):
    out=['import CompleteTable','open RunNames Retired CompleteTable'] if lean else [
        'From Stdlib Require Import List.', 'Import ListNotations.', 'Require Import RunNames Retired CompleteTable.']
    def view(q):
        s='empty'
        for i in range(3):
            if q&(1<<i):s=f'(Join (singleton {i}) {s})'
        return s
    def emit(term,v):
        j=len(out)
        out.append((f'example : {term} = {v} := rfl' if lean else
                    f'Example case_{j} : {term} = {v}. Proof. reflexivity. Qed.'))
    for n,notes,q,values in xs:
        if not values:continue
        l='noRows'
        for mask,v in notes:l=f'(post {view(mask)} {v} {l})'
        emit(f'lower {n} {l} {view(q)}',min(values)+int(wrong))
        if wrong:break
        emit(f'upper {n} {l} {view(q)}',max(values))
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
        print('REJECT wrong first label' if wrong else 'PASS exact lower and upper grants',p.name,digest(p))

if __name__=='__main__':
    xs,rows,checks=[],[],[]
    for n in range(4):
        cases=partial(n) if n<3 else [(),((3,2),),((6,0),),((3,2),(6,0)),((3,1),(6,1))]
        r,c=sample(n,cases)
        rows+=r
        checks+=c
        xs.extend((n,*entry) for entry in c if entry[2])
    print(len(xs),'compatible query intervals checked in each proof system.')
    native(rows,checks)
    for lean in [True,False]:
        with TemporaryDirectory() as td:prove(xs,lean,Path(td))
