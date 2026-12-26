"""A direct price and mark probe over the four branches and small boundary cases."""
from tempfile import TemporaryDirectory
from pathlib import Path
import shutil
from verify import run,require,digest,LEAN,ROCQ,ROOT,PINS,OLD,OLDER
from check import inspect,price,issue,native


def render(xs,lean,wrong):
    out=['import Isolated','open RunNames Isolated'] if lean else [
        'From Stdlib Require Import Arith.', 'Require Import RunNames Isolated.', 'Open Scope nat_scope.']
    def emit(term,value):
        j=len(out)
        out.append((f'example : {term} = {value} := rfl' if lean else
                    f'Example case_{j} : {term} = {value}. Proof. reflexivity. Qed.'))
    for p,r in xs:
        emit(f'Cost {p} {r}',price(p,r)+int(wrong))
        if wrong:break
        for (desk,j),label in inspect(p,r).items():
            emit(f'Assign {p} {r} {desk} {j-1}',label)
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
        print('REJECT wrong first label' if wrong else 'PASS exact layout queries',p.name,digest(p))

if __name__=='__main__':
    xs=[(4,9),(0,9),(1,9),(4,0),(4,1),(2,8),(3,4),(3,7)]
    rows=[q for p,r in xs for q in issue(p,r,inspect(p,r))]
    print(len(xs),'prices and',len(rows),'local marks.')
    native(rows)
    for lean in [True,False]:
        with TemporaryDirectory() as td:prove(xs,lean,Path(td))
