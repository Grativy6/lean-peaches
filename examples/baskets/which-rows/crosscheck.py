"""Remove each row in turn. Ask the formal completion functions whether another value fits."""
from tempfile import TemporaryDirectory
from pathlib import Path
import shutil
from verify import run,require,digest,LEAN,ROCQ,ROOT,PINS,OLD,OLDER,EXTRA
from check import cases,native


def render(xs,lean,wrong):
    out=['import Keep','open RunNames Retired CompleteTable Keep'] if lean else [
        'From Stdlib Require Import List.', 'Import ListNotations.', 'Require Import RunNames Retired CompleteTable Keep.']
    def view(i):
        t='empty'
        for k in range(3):
            if i>>k&1:t=f'(Join (Retired.singleton {k}) {t})'
        return t
    def emit(term,value):
        i=len(out)
        out.append((f'example : {term} = {value} := rfl' if lean else
                    f'Example case_{i} : {term} = {value}. Proof. reflexivity. Qed.'))
    for text,status in xs:
        n=len(text).bit_length()-1
        for j,flag in enumerate(status):
            ledger='noRows'
            for i,x in enumerate(text):
                if i!=j:ledger=f'(post {view(i)} {x} {ledger})'
            lo=int(text[j])-int(flag=='-')
            hi=int(text[j])+int(flag=='+')
            emit(f'lower {n} {ledger} {view(j)}',lo+int(wrong))
            if wrong:return '\n'.join(out)+'\n'
            emit(f'upper {n} {ledger} {view(j)}',hi)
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
        print('REJECT wrong first label' if wrong else 'PASS deletion intervals',p.name,digest(p))

if __name__=='__main__':
    xs,counts=cases(3)
    print(len(xs),'policies,',sum(len(x) for x,code in xs),'row deletions')
    require(native(xs,3)==counts,'wrong census')
    for lean in [True,False]:
        with TemporaryDirectory() as td:prove(xs,lean,Path(td))
