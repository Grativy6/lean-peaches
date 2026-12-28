"""Compare two activity builds, exact counting and unrestricted tiny assignments."""
from collections import Counter
from itertools import product,permutations,combinations
from pathlib import Path
from tempfile import TemporaryDirectory
from functools import lru_cache
from math import comb
import subprocess
from verify import ROOT,require,digest

def csv(xs):return ','.join(map(str,xs))
def binary(x,b):return format(x,f'0{b}b') if b else '-'
def charge(c,b,k):
    span=1<<(b-k)
    occupied=[]
    floor=[]
    for n in c:
        q,r=divmod(n,span)
        occupied.append(q+bool(r))
        floor.append(q*(q-1)//2*span**2+q*r*span)
    need=sum(occupied)
    return dict(sizes=c,width=b,read=k,span=span,available=1<<k,need=need,
                by_group=tuple(floor),minimum=sum(floor),pairs=sum(comb(n,2) for n in c),
                fits=need<=1<<k)

def quote(r):
    if not r['fits']:return f"over {r['need']} {r['available']}"
    return f"fit {r['need']} {r['minimum']} {r['pairs']} "+csv(r['by_group'])

def read_line(groups,b,k):
    return f"read {b} {k} "+';'.join(','.join(binary(x,b) for x in g) for g in groups)

def quote_line(c,b,k):return f"price {b} {k} {csv(c)}"

def audit(groups,b,k):
    c=tuple(map(len,groups))
    all_words=[x for g in groups for x in g]
    if len(all_words)!=len(set(all_words)):return dict(status='duplicate')
    heads=tuple(tuple(x>>(b-k) for x in g) for g in groups)
    seen=set()
    profile=[]
    wasted=0
    for row in heads:
        if seen.intersection(row):return dict(status='mixed')
        seen.update(row)
        profile.append(sum(a!=b for a,b in combinations(row,2)))
        wasted+=int(sum(0<v<1<<(b-k) for v in Counter(row).values())>1)
    price=charge(c,b,k)
    require(price['fits'] and sum(profile)>=price['minimum'] and price['need']<=len(seen),'impossible audit')
    require((sum(profile)==price['minimum'])==(wasted==0),'equality law')
    return dict(status='audit',used=len(seen),actual=sum(profile),profile=tuple(profile),**price)

def result(r):
    if r['status']!='audit':return r['status']
    return f"audit {r['used']} {r['actual']} "+csv(r['profile'])+' '+quote(r)

def packed(c,b,k):
    span=1<<(b-k)
    edge=0
    out=[]
    for v in c:
        out.append(tuple(range(edge,edge+v)))
        edge+=((v+span-1)//span)*span
    require(edge<=1<<b,'overfull')
    return tuple(out)

def desk(prog,b=6):
    sizes=(1,4,10,12,8)
    req=[f'write {b} 1,4,10,12,8 3,3,3,3,3 {i} {x}' for i,n in enumerate(sizes) for x in range(n)]
    raw=subprocess.check_output([prog],input='\n'.join(req)+'\n',text=True,timeout=10)
    rows=[[] for _ in sizes]
    for q,line in zip(req,raw.splitlines()):
        i,x=map(int,q.split()[-2:])
        fields=line.split()
        require(len(fields)==4 and fields[0]=='packet' and len(fields[-1])==b,'earlier sender')
        require(fields[1].replace('-','')+fields[2].replace('-','')==fields[3],'sender fields')
        require(int(fields[2].replace('-','') or '0',2)==x,'sender page')
        rows[i].append(int(fields[3],2))
    require(tuple(map(len,rows))==sizes,'missing transmissions')
    return tuple(map(tuple,rows))

def altered(groups,split):
    # Reallocate the ten pages under prefix 00 only. Keep the other four totals unchanged.
    return groups[:2]+(tuple(range(split))+tuple(range(8,8+10-split)),)+groups[3:]

def build(d,opt,old=False):
    output=d/f'panel{opt}{old}'
    subprocess.run(['rustc','-C','overflow-checks=true','--edition=2021','-Dwarnings','-C',f'opt-level={opt}',
                    str(ROOT/('previous/stop.rs' if old else 'read.rs')),'-o',str(output)],timeout=90,check=True)
    return output

def compare(programs,batch):
    if not batch:return
    text='\n'.join(k for k,v in batch)+'\n'
    for prog in programs:
        p=subprocess.run([prog],input=text,capture_output=True,text=True,timeout=45,check=True)
        answers=p.stdout.splitlines()
        require(len(answers)==len(batch) and not p.stderr,'One answer per line')
        for (cmd,y),v in zip(batch,answers):
            require(y==v,(prog.name,cmd,y,v))



@lru_cache(None)
def feasible(counts,h,s):
    if not any(counts):return frozenset({(0,0)})
    if not h:return frozenset()
    out=set()
    for i,n in enumerate(counts):
        for a in range(1,min(s,n)+1):
            reduced=counts[:i]+(n-a,)+counts[i+1:]
            for used,left in feasible(reduced,h-1,s):
                out.add((used+1,left+comb(a,2)))
    return frozenset(out)

def rates(progs):
    batch=[]
    stats=Counter()
    for n in range(1,4):
        for c in product(range(1,6),repeat=n):
            for b in range(5):
                for k in range(b+1):
                    r=charge(c,b,k)
                    poss=feasible(c,1<<k,1<<(b-k))
                    require(r['fits']==bool(poss),'fit')
                    batch.append((quote_line(c,b,k),quote(r)))
                    stats['queries']+=1
                    if poss:
                        stats['fits']+=1
                        require(min(x for x,_ in poss)==r['need'] and
                                r['pairs']-max(y for _,y in poss)==r['minimum'],'bounds')
                        require((r['need'],r['pairs']-r['minimum']) in poss,'joint')
                        require((r['minimum']==0)==(max(c)<=1<<(b-k)),'quiet')
                        w=packed(c,b,k)
                        observed=audit(w,b,k)
                        require(observed['status']=='audit' and observed['actual']==r['minimum'],'witness')
                        batch.append((read_line(w,b,k),result(observed)))
                        stats['separate']+=r['minimum']>0
    compare(progs,batch)
    print('PASS exhaustive occupancies',dict(stats))

def all_assignments(progs):
    batch=[]
    values=Counter()
    for b in range(4):
        for n in range(1,4):
            for c in product([1,2],repeat=n):
                for words in permutations(range(1<<b),sum(c)):
                    rows=tuple(words[sum(c[:i]):sum(c[:i+1])] for i in range(n))
                    values['placements']+=1
                    for k in range(b+1):
                        r=audit(rows,b,k)
                        values[r['status']]+=1
                        if r['status']=='audit':
                            values['attain']+=r['actual']==r['minimum']
                            values['fewest_but_loose']+=r['actual']>r['minimum'] and r['used']==r['need']
                        batch.append((read_line(rows,b,k),result(r)))
                        if len(batch)==4000:
                            compare(progs,batch)
                            batch=[]
    compare(progs,batch)
    print('PASS every ordered assignment',dict(values))

def edges(progs,old):
    require(digest(ROOT/'previous/stop.rs')=='af2e49035566a878f14b3f170979d5e85bce8b9ffd78d89c70d1b2164178a5d8','prior reader changed')
    batch=[]
    for b in [6,7]:
        rows=desk(old,b)
        for k in range(b+1):
            line=read_line(rows,b,k)
            r=audit(rows,b,k)
            batch.append((line,result(r)))
            print('Desk',b,k,result(r))
        if b==6:
            for x in range(2,9):
                w=altered(rows,x)
                r=audit(w,b,3)
                require(r['used']==7 and r['actual']==32+x*(10-x),'rewiring')
                batch.append((read_line(w,b,3),result(r)))
            print('PASS seven splits of ten. Central 5 + 5 costs nine extra pairs.')
    for c,b,k in [((1_000_000,)*128,60,7),((1_000_000,)*128,60,60),
                  ((1,)*128,0,0),((4096,),12,0),((1<<10,1<<10),12,8),((1,),0,0)]:
        r=charge(c,b,k)
        batch.append((quote_line(c,b,k),quote(r)))
    for b,k,rows in [(60,59,((0,1,2**60-1),)),(12,12,(tuple(range(4096)),)),(1,0,((1,1),(1,))),
                     (3,1,((0,1),(2,3))),(2,2,((0,0),)),(60,0,((2**60-1,),))]:
        batch.append((read_line(rows,b,k),result(audit(rows,b,k))))
    bad=['','read','read 60 0 0','price 0 1 2','read 2 0 2','price 61 1 2','read 2 3 11',
         'read 1 1 0;','read 2 1 00,,11','read 1 0 x','read 3 0 001,010,10',
         'read 0 0 0','read 2 1 10;1x','read 1 0 0,0,2','read 2 0 --',
         'price 2 1 +2','price 2 1 01','price 2 1 0','price 10 3 1000001',
         'price 8 2 '+csv((1,)*129),'price 0 0 1\t2','price 2 2 １','x'*262145,
         'read 1 1 '+';'.join(['0']*129),'read 1 1 '+csv([1]*4097)]
    compare(progs,batch+[(cmd,'invalid') for cmd in bad])
    print('PASS',len(batch),'applications and boundaries,',len(bad),'malformed requests')

if __name__=='__main__':
    print(subprocess.check_output(['rustc','--version'],text=True).strip(),digest(ROOT/'read.rs'))
    with TemporaryDirectory() as td:
        d=Path(td)
        progs=[build(d,o) for o in [0,3]]
        old=build(d,3,True)
        rates(progs)
        edges(progs,old)
        all_assignments(progs)
