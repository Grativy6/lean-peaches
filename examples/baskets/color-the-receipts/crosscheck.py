"""Every proper pinned coloring through dimension three, decoded in both proof systems."""
from tempfile import TemporaryDirectory
from pathlib import Path
import shutil
from itertools import product
from verify import run,require,digest,LEAN,ROCQ,ROOT,PINS,OLD,OLDER,EXTRA
from check import graph,recover
from compare import native


def fixtures():
    cases=[]
    for n in range(4):
        lower=graph(n)
        for other in product(range(3),repeat=2**n-1):
            colors=(0,)+other
            if all(colors[x]!=colors[y] for x,parents in enumerate(lower) for y in parents):
                cases.append((n,colors,recover(colors,lower)))
    require(len(cases)==47,'wrong size')
    return cases


def render(xs,lean,wrong):
    sep=', ' if lean else '; '
    out=['import Paint','open RunNames Retired Paint'] if lean else [
        'From Stdlib Require Import List.', 'Import ListNotations.', 'Require Import RunNames Retired Paint.']
    def emit(left,right):
        j=len(out)
        out.append((f'example : {left} = {right} := rfl' if lean else
                    f'Example case_{j} : {left} = {right}. Proof. reflexivity. Qed.'))
    def vertex(j):
        return 'empty' if not j else '(fun i => '+mask(j)+')'
    def mask(j):
        expression='off'
        for bit in [0,1,2]:
            if j&(1<<bit):expression=f'orB (sameN i {bit}) ({expression})'
        return expression
    def table(values,n):
        if n==0:return str(values[0])
        h=len(values)//2
        return f'(if x {n-1} then {table(values[h:],n-1)} else {table(values[:h],n-1)})'
    if wrong:
        emit('walk 1 (fun x => if x 0 then 1 else 0) (singleton 0)','1')
        return '\n'.join(out)+'\n'
    for j,(n,colors,a) in enumerate(xs):
        code='paintTest'+str(j)
        out.append(('def '+code+(' (_x : Seen) : Nat := ' if n==0 else ' (x : Seen) : Nat := ') if lean else 'Definition '+code+' (x : Seen) : nat := ')+table(colors,n)+('' if lean else '.'))
        for i,x in enumerate(colors):
            v=vertex(i)
            terms=[f'walk {n} {code} {v}',f'Other {n} (walk {n} {code}) {v}',f'Shade {n} (walk {n} {code}) {v}']
            left='['+sep.join(terms)+']'
            right='['+sep.join(map(str,[a[i],i.bit_count()-a[i],x]))+']'
            emit(left,right)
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
        print('REJECT wrong first label' if wrong else 'PASS all tiny cube reductions',p.name,digest(p))

if __name__=='__main__':
    xs=fixtures()
    print(len(xs),'colorings,',sum(len(x[1]) for x in xs),'vertices. Left grant, right grant, repaint.')
    results=native()
    for n in range(4):
        require(sum(results[n])==sum(1 for item in xs if item[0]==n),'tiny graph')
    for lean in [True,False]:
        with TemporaryDirectory() as td:prove(xs,lean,Path(td))
