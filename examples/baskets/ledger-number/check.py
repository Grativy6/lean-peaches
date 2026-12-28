"""Separate binary recurrence, direct enumeration, and two optimized variants of the Rust indexer."""
from itertools import product
from math import comb
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory
from functools import lru_cache
import subprocess
from verify import ROOT,require,digest
from previous.check import parts,csv,compare,summarize,ledger,numbers
from previous import check as previous

def build(folder,opt,name='catalog'):
    dst=folder/f'{name}{opt}'
    src=ROOT/('catalog.rs' if name=='catalog' else 'previous/twomore.rs')
    subprocess.run(['rustc','--edition=2021','-Dwarnings','-C','overflow-checks=true','-C',
                    f'opt-level={opt}',str(src),'-o',str(dst)],timeout=90,check=True)
    return dst

@lru_cache(maxsize=32768)
def spectrum(r):
    """First edge unused, or spend one on it and leave it available."""
    if not r:return (1,)
    base=spectrum(r[1:])
    if len(r)<2 or min(r[0],r[1])==0:return base
    pos=spectrum((r[0]-1,r[1]-1)+r[2:])
    out=list(base)+(max(0,len(pos)+1-len(base)))*[0]
    for j,v in enumerate(pos,1):out[j]+=v
    return tuple(out)

def count(r,j):
    v=spectrum(r)
    return sum(v) if j is None else (v[j] if 0<=j<len(v) else 0)

def bits(n):
    return max(0,n-1).bit_length() if n else None

def branch(r):
    return (r[0]-1,r[1]-1)+r[2:]

def lookup(r,j,i):
    """Follow the same order as the formal finite catalog. Index from zero."""
    require(0<=i<count(r,j),'unavailable page')
    out=[]
    while r:
        used=0
        while i>=count(r[1:],j):
            i-=count(r[1:],j)
            require(len(r)>1 and min(r[0],r[1])>0 and j!=0,'bad branch')
            r=branch(r)
            if j is not None:j-=1
            used+=1
        out.append(used)
        r=r[1:]
    require(i==0 and j in (0,None),'page residue')
    return tuple(out)

def find(r,j,z):
    require(len(z)==len(r) and (j is None or j==sum(z)) and min(z)>=0,'bad profile')
    index=0
    for x in z:
        for _ in range(x):
            require(len(r)>1 and min(r[0],r[1])>0 and j!=0,'insufficient capacity')
            index+=count(r[1:],j)
            r=branch(r)
            if j is not None:j-=1
        r=r[1:]
    return index

def mode(j):return '*' if j is None else str(j)

def get(r,j,i):return f'get {mode(j)} {i} {csv(r)}'
def key(r,j,z):return f'find {mode(j)} {csv(z)} {csv(r)}'
def summary(r):return 'sizes '+csv(r),'sizes '+csv(spectrum(r))

def result(r,j,i,z=None):
    n=count(r,j)
    if not n:return 'empty'
    if i>=n:return f'outside {n} {bits(n)}'
    if z is None:z=lookup(r,j,i)
    require(find(r,j,z)==i,'ranking failed')
    return f'page {n} {bits(n)} {i} {csv(z)}'

def assemble(a,b,base,z):
    """Translate to zero, one and two added flags in each original bin."""
    d=tuple(x+y for x,y in zip(base['base'],z))
    t=tuple(x-y-w for x,y,w in zip(base['room'],(0,)+z,z))
    s=tuple(x-y-w for x,y,w in zip(a,t,d))
    require(ledger(s,t,d)==(a,b),'ledger mismatch')
    return s,t,d

def direct(r):
    domains=[range(min(x,y)+1) for x,y in zip(r,r[1:]+(0,))]
    return [z for z in product(*domains) if all(x+y<=w for x,y,w in zip((0,)+z,z,r))]

def fib(m):
    x,y=1,1
    for _ in range(m):x,y=y,x+y
    return x

def unit_block(r):
    on=[i for i,x in enumerate(r) if x>0]
    return not on or sum(r)==len(on)==on[-1]-on[0]+1

def check_programs(progs):
    totals=Counter()
    batch=[]
    for n in range(1,8):
        for m in range(8):
            for r in parts(m,n):
                all_z=direct(r)
                totals['profiles']+=1
                totals['ledgers']+=len(all_z)
                require(len(all_z)<=fib(m) and (len(all_z)==fib(m))==unit_block(r),'Fibonacci ceiling')
                brute=Counter(map(sum,all_z))
                require(spectrum(r)==tuple(brute[k] for k in range(max(brute)+1)),'spectrum')
                batch.append(summary(r))
                for j in [None,*range(m//2+2)]:
                    zs=all_z if j is None else [z for z in all_z if sum(z)==j]
                    if j is not None:
                        require(len(zs)<=(comb(m-j,j) if j<=m else 0),'binomial bound')
                    require(count(r,j)==len(zs),'count')
                    for i,z in enumerate(zs):
                        require(lookup(r,j,i)==z,'not lexicographic')
                        v=result(r,j,i,z)
                        batch.extend([(get(r,j,i),v),(key(r,j,z),v)])
                        totals['round_trips']+=1
                    batch.append((get(r,j,len(zs)),result(r,j,len(zs))))
                if len(batch)>4000:
                    totals['requests']+=len(batch)
                    compare(progs,batch)
                    batch=[]
    totals['requests']+=len(batch)
    compare(progs,batch)
    print('PASS direct enumeration and round trips',dict(totals))

def large(progs):
    cases=[(1,)*m for m in [5,17,23,24,25,26,42,128]]+[(4,2,3,2,4),(64,64),(1,0,1),(128,), (0,)*128,(2,)*64,(3,0,1,4)*16]
    batch=[]
    for r in cases:
        spec=spectrum(r)
        if all(t==1 for t in r):
            require(sum(spec)==fib(len(r)),'Fibonacci')
            require(spec==tuple(comb(len(r)-j,j) for j in range(len(r)//2+1)),'binomial')
        batch.append(summary(r))
        for j in [None,0,1,len(spec)-1,len(spec),spec.index(max(spec))]:
            n=count(r,j)
            batch.append((get(r,j,n),result(r,j,n)))
            if n:
                for idx in sorted({0,n//2,n-1}):
                    z=lookup(r,j,idx)
                    expect=result(r,j,idx,z)
                    batch.extend([(get(r,j,idx),expect),(key(r,j,z),expect)])
        print('capacities',len(r),'mass',sum(r),'all',sum(spec),'bits',bits(sum(spec)),
              'largest group',max(spec),'bits',bits(max(spec)))
    bad=['','get 0 0','get - 0 1','get * 1 01','get * +1 1','get * -1 0','get * 1.0 1',
         'get 01 0 1','find * 00 1','find * 1 1,','sizes 1,,2','sizes -1','sizes 129',
         'sizes 64,65','sizes '+csv((0,)*129),'sizes 1 2','get * 0 1 1','sizes ๑','get 129 0 0',
         'get * 0\t0','get * '+str(2**128)+' 1','x'*2049]
    extra=[('find * 1 1','absent 1 0'),('find * 1,1,0 2,1,2','absent 3 2'),
           ('find 1 0,0 1,1','absent 1 0'),('find 2 1,0 1,1','absent 0 0'),
           ('find * 0 1,1','absent 2 1'),('get * '+str(2**128-1)+' 1','outside 1 0')]
    compare(progs,batch+[(x,'invalid') for x in bad]+extra)
    print('PASS',len(cases),'profiles',len(batch),'requests and',len(bad)+len(extra),'controls per build')

def check_previous(d):
    require(digest(ROOT/'previous/check.py')=='bc277182461f0415c3ba4ad52ed944ed354ae1974a2ca883fbdde93f42c1beb2' and
            digest(ROOT/'previous/twomore.rs')=='8de0d0c45068e0cfa783799811df7b8826b1cc17b22c051524ef71a8ec937e8e','previous sources')
    old=build(d,3,'twomore')
    pairs=tables=0
    for n in range(1,6):
        for m in range(6):
            ways={}
            for c in parts(m,3*n):
                ab=ledger(c[0::3],c[1::3],c[2::3])
                ways.setdefault(ab,set()).add(c)
            batch=[]
            for (a,b),cs in ways.items():
                s=summarize(a,b)
                r=s['room']
                require(sum(spectrum(r))==len(cs),'count vs ledger')
                found=set()
                for i in range(len(cs)):
                    z=lookup(r,None,i)
                    found.add(tuple(x for row in zip(*assemble(a,b,s,z)) for x in row))
                require(found==cs,'ledger set')
                batch.append((previous.query(a,b,s['low']),previous.display(previous.select(a,b,s,s['low']))))
                pairs+=1;tables+=len(found)
            compare([old],batch)
    print('PASS earlier Rust budgets, numerical tables',pairs,'all count ledgers',tables)

if __name__=='__main__':
    print(subprocess.check_output(['rustc','--version'],text=True).strip(),digest(ROOT/'catalog.rs'))
    with TemporaryDirectory() as td:
        d=Path(td)
        progs=[build(d,k) for k in (0,3)]
        check_programs(progs)
        large(progs)
        check_previous(d)
