"""Compare public example indices for each actual case and method at three sizes."""
from tempfile import TemporaryDirectory
from pathlib import Path
import shutil
from verify import run,require,digest,LEAN,ROCQ,ROOT,PINS,OLD,OLDER
from check import grid,native,predictions


def render(xs,lean,wrong):
    sep=', ' if lean else '; '
    out=['import ShowAnother','open RunNames ShowAnother'] if lean else [
        'From Stdlib Require Import List.', 'Import ListNotations.', 'Require Import RunNames ShowAnother.']
    for j,(n,x,b) in enumerate(xs):
        fixed,hidden,_=predictions(n,x,b)
        values=[int(w.split()[0]) for w in [fixed,hidden]]
        terms=[f'Partition {n//2} {x}',f'Picker {"lit" if b else "off"} {x}']
        if wrong:values[1]=1-values[1]
        left='['+sep.join(terms)+']'
        label='['+sep.join(map(str,values))+']'
        out.append((f'example : {left} = {label} := rfl' if lean else
                    f'Example case_{j} : {left} = {label}. Proof. reflexivity. Qed.'))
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
        print('REJECT wrong first label' if wrong else 'PASS exact picker queries',p.name,digest(p))

if __name__=='__main__':
    cases=grid(2,3)+grid(17,17)
    native(cases)
    print(len(cases),'queries, direct fixed and switch outputs. Filename exposure is a separate runtime control.')
    for lean in [True,False]:
        with TemporaryDirectory() as td:prove(cases,lean,Path(td))
