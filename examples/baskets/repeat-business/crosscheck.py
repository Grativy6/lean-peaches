"""Compare linked-packet candidate tests, one-edge directions and exact counts."""
from tempfile import TemporaryDirectory
from pathlib import Path
from itertools import product
import shutil
from verify import run,require,digest,LEAN,ROCQ,ROOT,PINS,OLD,OLDER,EXTRA
from check import check,call,build,label,packed

def view(v):
    x='empty'
    for k,b in enumerate(v):
        if b:x=f'(Join (Retired.singleton {k}) {x})'
    return x

def render(xs,lean,wrong):
    if lean:
        out=['import Dispatch','open RunNames Retired CompleteTable Keep Roof Fingerprint Partner Dispatch']
    else:
        out=['From Stdlib Require Import List.', 'Import ListNotations.',
             'Require Import RunNames Retired CompleteTable Keep Roof Fingerprint Partner Dispatch.']
    def emit(term,x):
        i=len(out)
        out.append((f'example : {term} = {x} := rfl' if lean else
                    f'Example case_{i} : {term} = {x}. Proof. reflexivity. Qed.'))

    for term,value in xs:
        emit(term,value+int(wrong))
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
        print('REJECT wrong first label' if wrong else 'PASS Rust ambiguity and turn results and counts',p.name,digest(p))




def grid(exes):
    xs=[]
    for n in (3,5,7):
        for i in range(n):
            for b in (0,1):
                msg=packed(n,'free',[label(n,i,b)])
                a,c=(int(call(exe,[msg])[0].split()[-1]) for exe in exes)
                check(a==c and a.bit_count()==2 and a>>i&1,'first edge')
                xs.append((f'Turn {n} {["off","lit"][b]} {i}',(a^(1<<i)).bit_length()-1))
    for t in range(5):
        for w in product((0,1),repeat=t):
            words=list(product((0,1),repeat=t))
            msgs=[packed(5,'free',[label(5,0,b) if see else None
                  for b,see in zip(s,w)]) for s in words]
            left,right=(call(exe,msgs) for exe in exes)
            check(left==right,'builds disagree')
            count=0
            for s,trace in zip(words,left,strict=True):
                final=int(trace.split()[-1])
                check(final&1,'real input excluded')
                live=int(final.bit_count()>1)
                xs.append((f'mark (Survives {t} {view(w)} {view(s)})',live))
                count+=live
            xs.append((f'Remaining {t} {view(w)}',count))
    return xs

if __name__=='__main__':
    with TemporaryDirectory() as d:xs=grid([build(Path(d),k) for k in (0,3)])
    print(len(xs),'equalities per language. Both directions on 3, 5, 7. All watches and traces through four on five outlets.')
    for lean in (True,False):
        with TemporaryDirectory() as d:prove(xs,lean,Path(d))
