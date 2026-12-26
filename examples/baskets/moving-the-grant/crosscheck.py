"""Check all targets from plan 17 plus the maximum shift in each direction."""
from tempfile import TemporaryDirectory
from pathlib import Path
import shutil
from verify import run,require,digest,LEAN,ROCQ,ROOT,PINS,OLD,OLDER,EXTRA
from check import cases,lower,upper,native


def render(xs,lean,wrong):
    sep=', ' if lean else '; '
    out=['import Bridge','open RunNames Grants Bridge'] if lean else [
        'From Stdlib Require Import List.', 'Import ListNotations.', 'Require Import RunNames Grants Bridge.']
    def row(x):return '['+sep.join(map(str,x))+']'
    def emit(term,value):
        i=len(out)
        out.append((f'example : {term} = {value} := rfl' if lean else
                    f'Example case_{i} : {term} = {value}. Proof. reflexivity. Qed.'))
    for a,b in xs:
        x,y=row(a),row(b)
        emit(f'Shift {x} {y}',9-sum(lower(a,b))+int(wrong))
        if wrong:break
        emit(f'low {x} {y}',row(lower(a,b)))
        emit(f'high {x} {y}',row(upper(a,b)))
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
        print('REJECT wrong first label' if wrong else 'PASS exact bridge queries',p.name,digest(p))

if __name__=='__main__':
    plans=cases()
    rows=[(plans[17],b) for b in plans]+[(plans[0],plans[-1]),(plans[-1],plans[0])]
    print(len(rows),'pairs. Hold size and maximum and minimum profiles.')
    native(rows)
    for lean in [True,False]:
        with TemporaryDirectory() as td:prove(rows,lean,Path(td))
