"""Construct labels by assigning partners to early positions, then count equal-mark pairs."""
from itertools import combinations
from pathlib import Path
from collections import defaultdict,Counter
from math import comb
import subprocess
from tempfile import TemporaryDirectory
from verify import ROOT,digest,require


def make(p,r,q):
    h=r//2
    width=p*h+r%2
    require(3<=p and 2<=r and 0<=q<=p*(h-1),'domain')
    out=[[None for j in range(r)] for d in range(p)]
    early=[(t,d) for t in range(h) for d in range(p)]
    for code,(t,d) in enumerate(early):
        out[d][t]=code
    if r%2:
        for row in out:row[h]=p*h
    for index,(t,d) in enumerate(early):
        shifted=index<q
        out[d][-1-t]=out[(d+(2 if shifted else 1))%p][t+int(shifted)]
    require(set(sum(out,[]))==set(range(width)),'alphabet')
    return out


def faults(strips):
    # No score formula here. Group equal marks, then find coexisting pairs by rank sum.
    r=len(strips[0])
    buckets=defaultdict(list)
    for d,row in enumerate(strips):
        require(len(set(row))==len(row),'local duplication')
        for j,val in enumerate(row,1):buckets[val].append((d,j))
    result=set()
    for group in buckets.values():
        for (d,i),(e,j) in combinations(group,2):
            require(d!=e and i+j>r,'inside duplication')
            if i+j==r+1:
                row=[0]*len(strips)
                row[d],row[e]=i,j
                result.add(tuple(row))
    return result


def slots(p,r,q):
    strips=make(p,r,q)
    inside=comb(p+r,p)
    extra=comb(p+r,p-1)-p
    repeated=len(faults(strips))
    predicted=(r%2)*comb(p,2)+p*(r//2)-q
    require(repeated==predicted,'bad score')
    return inside,extra,repeated,','.join(str(item) for row in strips for item in row)


def native(xs):
    src=ROOT/'rust/range.rs'
    print(subprocess.check_output(['rustc','--version'],text=True).strip(),digest(src))
    bad=['2 9 0','4 9 13','3 1 0','3 7 0 1','4 10 -1','6 11 1','']
    data=''.join(f'{p} {r} {q}\n' for p,r,q in xs)+'\n'.join(bad)+'\n'
    want=[' '.join(map(str,slots(*query))) for query in xs]+['invalid']*len(bad)
    with TemporaryDirectory() as td:
        exe=Path(td)/'range'
        for level in [0,3]:
            subprocess.run(['rustc','--edition=2021','-Dwarnings','-C',f'opt-level={level}',
                            str(src),'-o',str(exe)],check=True,timeout=45)
            u=subprocess.run([exe],text=True,input=data,capture_output=True,check=True,timeout=90)
            require(not u.stderr and u.stdout.splitlines()==want,'Rust result mismatch')
            print('PASS Rust opt-level',level,len(xs),'layouts plus',len(bad),'bad requests')


def restricted(rows,cap):
    # Each coordinate is 0..9 and total exactly 10. Extra capacity is only code space.
    p=len(rows)
    def ways(n,left):
        if n==0:
            if not left:yield ()
            return
        for v in range(min(left,cap)+1):
            for rest in ways(n-1,left-v):yield (v,)+rest
    hist=Counter()
    for case in ways(p,cap+1):
        obs=[y for d,num in enumerate(case) for y in rows[d][:num]]
        hist[len(set(obs))]+=1
    return hist


if __name__=='__main__':
    cases=[(p,r,q) for p in range(3,7) for r in range(2,11) for q in range(p*(r//2-1)+1)]
    native(cases)
    print('Rust count vectors visited per build',sum(sum(slots(*row)[:2]) for row in cases))
    partials=[faults(make(4,9,q)) for q in range(13)]
    require(all(b<a for a,b in zip(partials,partials[1:])),'not nested')
    for q,expected in enumerate(partials):
        hist=restricted(make(4,9,q),9)
        require(sum(hist.values())==282 and hist[9]==len(expected)==22-q,'boundary')
    print('PASS desk 4 cap 9, all scores',*[len(s) for s in partials])
    extra=restricted(make(4,10,0),9)
    require(extra=={10:282},'20-label control')
    print('CONTROL 20 names, same five bits. All 282 extra patterns have ten unique marks.')
    require(4*(16//2)==32 and 4*(17//2)+1==33,'power boundary')
    print('CONTROL 16 copies across four branches fit 32 names. 17 copies require 33.')
