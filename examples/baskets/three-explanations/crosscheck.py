"""Read every branch and every promised alternative, in Lean and Rocq."""
from tempfile import TemporaryDirectory
from pathlib import Path
import shutil
from verify import run,require,digest,LEAN,ROCQ,ROOT,PINS,OLD,OLDER,EXTRA
from check import groups,native,walk


def render(xs,lean,wrong):
    out=['import ThirdChoice','open RunNames Printer Overlap ThirdChoice'] if lean else [
        'From Stdlib Require Import Arith.', 'Require Import RunNames Printer Overlap ThirdChoice.', 'Open Scope nat_scope.']
    def emit(term,value):
        j=len(out)
        out.append((f'example : {term} = {value} := rfl' if lean else
                    f'Example case_{j} : {term} = {value}. Proof. reflexivity. Qed.'))
    for a in range(8):
        for b in range(8):
            t,ok=walk(a,b)
            ix=int(t[::-1],2)
            emit(f'path Tree (digit {a}) (digit {b})',ix^int(wrong))
            if wrong:return '\n'.join(out)+'\n'
            emit(f'asN (outcome Tree (digit {a}) (digit {b}))',ok)
    for trace,options in xs.items():
        code=int(trace[::-1],2)
        for i,(a,b) in enumerate(options[:3]):
            emit(f'leftSheet {code} {i}',a)
            emit(f'rightSheet {code} {i}',b)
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
        print('REJECT wrong first label' if wrong else 'PASS exact paths and witnesses',p.name,digest(p))

if __name__=='__main__':
    g=groups()
    native()
    print('64 paths and verdicts, 24 witness pairs. Also reject a changed first path.')
    for lean in [True,False]:
        with TemporaryDirectory() as td:prove(g,lean,Path(td))
