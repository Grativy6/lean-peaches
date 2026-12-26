"""The same raw views, direct set oracle, Rust output and projected formal grants."""
from tempfile import TemporaryDirectory
from pathlib import Path
import shutil
from verify import run,require,digest,LEAN,ROCQ,ROOT,PINS,OLD,OLDER
from check import query,row,native


def render(xs,lean,wrong):
    sep=', ' if lean else '; '
    out=['import Retired','open RunNames Retired'] if lean else [
        'From Stdlib Require Import List.', 'Import ListNotations.', 'Require Import RunNames Retired.']
    def view(i):return ['empty','(singleton 0)','(singleton 1)','firstTwo'][i]
    for j,(n,kind,arg,x,y) in enumerate(xs):
        assert n==2
        _,labels=row(n,kind,arg,x,y)
        X,Y=view(x),view(y)
        code={'owner':f'Named 2 {view(arg)}','reserve':f'Reserve 2 {arg}','bad':'Bad 2'}[kind]
        terms=[code+' '+X,f'Other 2 ({code}) {Y}',f'count 2 (Meet {X} {Y})',f'count 2 (Join {X} {Y})']
        expected=list(labels)
        if wrong:expected[1]+=1
        left='['+sep.join(terms)+']'
        label='['+sep.join(map(str,expected))+']'
        out.append(f'example : {left} = {label} := rfl' if lean else
                   f'Example case_{j} : {left} = {label}. Proof. reflexivity. Qed.')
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
        for p in (OLD,ROCQ):
            shutil.copyfile(p,d/p.name)
            run(d,'rocq','c','-q',p.name)
        cmd=['rocq','c','-q','Grid.v']
    for wrong in [False,True]:
        p=d/cmd[-1]
        p.write_text(render(xs,lean,wrong),encoding='utf8',newline='\n')
        msg=run(d,*cmd,error=wrong)
        if wrong:require(('Grid.lean:3:' if lean else 'Grid.v", line 4,') in msg,msg[:400])
        print('REJECT wrong first label' if wrong else 'PASS exact allowance queries',p.name,digest(p))

if __name__=='__main__':
    xs=list(query(2))
    native(xs,range(3))
    print(len(xs),'two-receipt views and policies, 4 numbers per row.')
    for lean in [True,False]:
        with TemporaryDirectory() as td:prove(xs,lean,Path(td))
