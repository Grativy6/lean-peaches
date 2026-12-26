"""Reduce both extremal policies on all views of two through five receipts."""
from tempfile import TemporaryDirectory
from pathlib import Path
import shutil
from verify import run,require,digest,LEAN,ROCQ,ROOT,PINS,OLD,OLDER,EXTRA
from check import compare,build,table


def render(xs,lean,wrong):
    out=['import Roof','open RunNames Retired CompleteTable Keep Roof'] if lean else [
        'From Stdlib Require Import List.', 'Import ListNotations.', 'Require Import RunNames Retired CompleteTable Keep Roof.']
    def view(i):
        t='empty'
        for k in range(5):
            if i>>k&1:t=f'(Join (Retired.singleton {k}) {t})'
        return t
    def emit(term,value):
        i=len(out)
        out.append((f'example : {term} = {value} := rfl' if lean else
                    f'Example case_{i} : {term} = {value}. Proof. reflexivity. Qed.'))
    for n,row,func in xs:
        for i,x in enumerate(row):
            term=view(i)
            emit(f'{func} {n} {term}',int(x)+int(wrong))
            if wrong:return '\n'.join(out)+'\n'
            emit(f'Height {n} ({func} {n}) {term}',n+2*int(x)-i.bit_count())
            for k in range(n):
                j=i^(1<<k)
                emit(f'Height {n} ({func} {n}) (flip {term} {k})',n+2*int(row[j])-j.bit_count())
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
        print('REJECT wrong first label' if wrong else 'PASS corner grants and all neighboring heights',p.name,digest(p))

if __name__=='__main__':
    xs=[(n,table(n,k),name) for n in range(2,6) for k,name in [(None,'HalfRule'),(1,'Exception')]]
    print(len(xs),'policies,',sum(len(row) for _,row,_ in xs),'views,',sum(len(row)*(2+n) for n,row,_ in xs),'checks per language.')
    with TemporaryDirectory() as td:
        binaries=[build(name,Path(td),3) for name in ('select','roof')]
        for n,row,func in xs:
            hist=compare([row],binaries,True)
            require(hist=={2**n-(1 if func=='HalfRule' else n):1},(n,func,hist))
    for lean in [True,False]:
        with TemporaryDirectory() as td:prove(xs,lean,Path(td))
