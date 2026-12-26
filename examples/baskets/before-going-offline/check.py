"""Use explicit weak compositions as the oracle. Scope is prepaid quotas, no past spending."""
from itertools import product
from collections import Counter
from pathlib import Path
from math import comb
from tempfile import TemporaryDirectory
import subprocess
from verify import ROOT,digest,require


def plans(p,r):
    if p==1:
        yield (r,)
    else:
        for a in range(r+1):
            for tail in plans(p-1,r-a):
                yield (a,)+tail


def show(row,separator=','):
    return separator.join(map(str,row))


def native(rows):
    src=ROOT/'rust/catalog.rs'
    print(subprocess.check_output(['rustc','--version'],text=True).strip(),digest(src))
    inputs,expect=zip(*rows)
    with TemporaryDirectory() as td:
        for level in (0,3):
            exe=Path(td)/'catalog'
            subprocess.run(['rustc','--edition=2021','-Dwarnings','-C',f'opt-level={level}',
                            str(src),'-o',str(exe)],check=True,timeout=45)
            p=subprocess.run([exe],input='\n'.join(inputs)+'\n',capture_output=True,
                             text=True,timeout=90,check=True)
            require(not p.stderr and tuple(p.stdout.splitlines())==expect,'Rust disagreement')
            print('PASS Rust opt-level',level,len(inputs),'queries')


def grid(cases):
    for p,r in cases:
        allrows=list(plans(p,r))
        require(len(allrows)==len(set(allrows))==comb(r+p-1,p-1),'count')
        for i,row in enumerate(allrows):
            yield f'plan {p} {r} {i}',show(row)
            yield f'index {p} {r} '+show(row,' '),str(i)
        yield f'plan {p} {r} {len(allrows)}','invalid'


def desk():
    full=list(plans(4,9))
    ids={r:i for i,r in enumerate(full)}
    grants=[r for n in range(10) for r in plans(4,n)]
    require(len(full)==220 and len(grants)==715,'desk')
    for demand in grants:
        target=(demand[0]+9-sum(demand),*demand[1:])
        yield 'demand 4 9 '+show(demand,' '),f'{ids[target]} '+show(target)
    for d in full:
        can=[g for g in grants if all(x<=y for x,y in zip(d,g))]
        require(can==[d],'safe plan reused for different full demand')
    print('PASS all 715 demands through 9 and the unique safe plan for each full demand.')
    fixed=(3,2,2,2)
    for request in grants:
        got=tuple(min(x,y) for x,y in zip(request,fixed))
        yield f'serve 4 9 {ids[fixed]} '+show(request,' '),show(got)
    freq=Counter()
    for a,b in product(full,repeat=2):
        amount=sum(max(x,y) for x,y in zip(a,b))
        excess=amount-9
        require((excess>0)==(a!=b),'mixed grants')
        freq[excess]+=1
        yield f'switch 4 9 {ids[a]} {ids[b]}',str(amount)
    print('All 48400 ordered plan pairs. Worst excess without coordinated activation',sorted(freq.items()))
    require(freq[0]==220 and max(freq)==9,'overlap')
    print('CONTROL all 48180 distinct ordered pairs admit some unsafe mix before issuance.')


if __name__=='__main__':
    layouts=list(product(range(1,7),range(13)))
    rows=list(grid(layouts))
    print('PASS',len(layouts),'price inventories,',sum(comb(p+r-1,p-1) for p,r in layouts),'full plans')
    rows.extend(desk())
    rows.extend((f'plan 4 9 {v}','invalid') for v in range(221,256))
    rows.extend((w,'invalid') for w in ['plan 0 0 0','demand 4 9 9 0 1 0','index 2 9 3 5',
                'index 3 3 0 1','serve 2 3 4 2 3','plan 4 9 -1','plan 7 3 2',''])
    native(rows)
