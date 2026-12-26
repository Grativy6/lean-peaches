"""Probe the two proof languages and actual executable on the same public packets.
For these zero-or-one-omission test families, 0 or the absent pair mask is
a complete label. Treat both sides of an alternative as separate observations.
"""
from tempfile import TemporaryDirectory
from pathlib import Path
import shutil
from verify import run,require,digest,LEAN,ROCQ,ROOT,PINS,OLD,OLDER,EXTRA
from check import check,call,block,ring,build,direct,encode,largest

def render(xs,lean,wrong):
    if lean:
        out=['import Partner','open RunNames Retired CompleteTable Keep Roof Fingerprint Partner']
    else:
        out=['From Stdlib Require Import List.', 'Import ListNotations.',
             'Require Import RunNames Retired CompleteTable Keep Roof Fingerprint Partner.']
    def emit(term,x):
        i=len(out)
        out.append((f'example : {term} = {x} := rfl' if lean else
                    f'Example case_{i} : {term} = {x}. Proof. reflexivity. Qed.'))
    for n in range(3,8):
        emit('Best '+str(n),largest(n)+int(wrong))
        if wrong:return '\n'.join(out)+'\n'
    def spec(name,body):
        out.append(('def ' if lean else 'Definition ')+name+' := '+body+('' if lean else '.'))
    ty='Nat' if lean else 'nat'
    spec('sampleCode (n : '+ty+') (p : Plan) (i : '+ty+')',
         'total n (fun j => choose (p i j) (addN (power i) (power j)) zero)')
    spec('sampleOwners (n : '+ty+') (p q : Plan) (x : '+ty+')',
         'total n (fun i => choose (orB (sameN (sampleCode n p i) x) (sameN (sampleCode n q i) x)) (power i) zero)')
    for n,names,plan,public,found in xs:
        for k,p in enumerate(names):
            emit(f'Savings {n} {p}',sum(row[k].bit_count() for row in plan))
            alt=p if public or len(names)==1 else names[1-k]
            for i,row in enumerate(plan):
                require(row[k].bit_count()<=1,'single absent pair fixture')
                code=(1<<i)|row[k] if row[k] else 0
                emit(f'sampleCode {n} {p} {i}',code)
                emit(f'sampleOwners {n} {p} {alt} {code}',found[i][k])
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
        print('REJECT wrong first label' if wrong else 'PASS Rust candidate masks, shipment labels and prices',p.name,digest(p))



if __name__=='__main__':
    cases=[]
    for n in range(3,8):
        for s in range(0,n+1,2):
            cases.append((n,[f'(Block {s})'],block(n,s),False))
        for public in [False,True]:
            cases.append((n,[f'(Around {n} lit)',f'(Around {n} off)'],ring(n),public))
    msgs=[encode(p,v) for _,_,p,v in cases]
    with TemporaryDirectory() as td:
        left,right=(call(build(Path(td),opt),msgs) for opt in (0,3))
        check(left==right,'Rust builds')
    xs=[]
    for args,text in zip(cases,left,strict=True):
        found=[list(map(int,word.split(','))) for word in text.split()]
        check(found==direct(args[2],args[3]),'candidate masks')
        xs.append((*args,found))
    print(len(xs),'schedules,',sum(len(p)*n for n,p,_,_,_ in xs),'observations,',
          5+sum(len(p)*(1+2*n) for n,p,_,_,_ in xs),'checks per reader.')
    for lean in (True,False):
        with TemporaryDirectory() as d:prove(xs,lean,Path(d))
