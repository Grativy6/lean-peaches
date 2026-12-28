"""All source tests plus bounded histories through credit level two.
Python enumerates local tables. The Rust reader follows priced paths.
A source bit is an original, never an inference about a real person.
"""
from itertools import product
from functools import lru_cache
from collections import Counter
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
from compare import run

def allsets(n):return range(1<<n)
def sub(m):
    full=m
    while m:
        yield m
        m=(m-1)&full
    yield 0
def move(n,edges):
    all_=(1<<n)-1
    per=[edges>>(i*n)&all_ for i in range(n)]
    v=[0]
    for row in per:v.extend([x|row for x in v])
    return v
@lru_cache(None)
def possible(n,free):
    hop=move(n,free)
    return [[record for record in allsets(n) if source|hop[record]==record]for source in allsets(n)]
def pack(values,n):
    return sum(v<<(i*n)for i,v in enumerate(values))
def facts(n,edges):
    hop=move(n,edges)
    answers=[]
    for a in range(n):
        u=1<<a
        for _ in range(n):u|=hop[u]
        answers.append(u)
    return answers
def both(rows):
    it=iter(rows);a=b=next(it)
    for r in it:a&=r;b|=r
    return a,b
def stable(n,plain,seed):
    # Exercise the original #030 fixed points directly.
    good=possible(n,plain)[seed]
    low,high=both(good)
    return (0,n,plain,seed,0,0,low,high,high&~low,len(good),len(good)-1,seed.bit_count(),0,0)
def tick(n,free,paid):
    # Recreate the #020 exact-charge controls, with both covers.
    arcs=[[[] for i in range(n)] for _ in range(2)]
    for w,e in enumerate([free,paid]):
        for i,j in product(range(n),repeat=2):
            if e>>(i*n+j)&1:arcs[w][i].append(j)
    for source in range(n):
        queue=[(source,0)];seen=set(queue);reachable=0;totals=0
        for i,k in queue:
            reachable|=1<<i;totals|=1<<k
            for w in range(min(n-k+1,2)):
                for j in arcs[w][i]:
                    if (j,k+w) not in seen:
                        seen.add((j,k+w));queue.append((j,k+w))
        size=reachable.bit_count()
        yield (1,n,free,paid,source,0,reachable,size,(totals>>n)&1,(totals>>size)&1,
               totals,len(seen),0,0)

def budgets(n,free,paid,two):
    # Extend every admissible table by one budget at a time. Do not force
    # records at successive levels to include one another.
    nexts=possible(n,free)
    one=move(n,paid);cost2=move(n,two)
    plain=possible(n,free|paid|two)
    for seed in allsets(n):
        left=nexts[seed]
        middle=[(x,y)for x in left for y in nexts[seed|one[x]]]
        end=[(x,y,z)for x,y in middle for z in nexts[seed|one[y]|cost2[x]]]
        floor,ceiling=both(pack(t,n)for t in end)
        sortedEnd=[t for t in end if t[0]&~t[1]==0 and t[1]&~t[2]==0]
        assert both(pack(t,n) for t in sortedEnd)==(floor,ceiling)
        old=both(plain[seed])[0]
        yield (2,n,free,paid,two,seed,floor,ceiling,ceiling&~floor,len(end),len(sortedEnd),old,
               int(floor==ceiling),int(floor==ceiling==pack([old]*3,n)))

def graphs(n,pool):
    for raw in product(pool,repeat=n*n):
        yield tuple(sum(((v>>w)&1)<<k for k,v in enumerate(raw))for w in range(3))

def costs(n):
    for full in allsets(n*n):
        base=facts(n,full)
        freeSubsets=list(sub(full))
        totals=[10**5]*(1<<n);counts=[0]*(1<<n)
        pre=10**5
        for clean in freeSubsets:
            solutions=possible(n,clean);fee=(full^clean).bit_count()
            everyone=True
            for s,vals in enumerate(solutions):
                target=0
                for i in range(n):
                    if s>>i&1:target|=base[i]
                if vals!=[target]:
                    everyone=False;continue
                if fee<totals[s]:totals[s]=fee;counts[s]=0
                if fee==totals[s]:counts[s]+=1
            if everyone:pre=min(pre,fee)
        for s,t in enumerate(totals):
            assert t<10**5
            yield (3,n,full,s,0,0,t,counts[s],int(pre<10**5),pre if pre<10**5 else 0,0,0,0,0)

def build():
    for n in range(4):
        for f,s in product(allsets(n*n),allsets(n)):
            yield stable(n,f,s)
        yield from costs(n)
        if n:
            for f,p,t in graphs(n,range(8) if n<3 else range(3)):
                if not t:yield from tick(n,f,p)
                yield from budgets(n,f,p,t)
    for n,b in product(range(1,13),range(9)):
        # Reverse until the unique paid step would exceed the evidence.
        k=0;i=n-1;left=b
        while i or left:
            if not i:i=n-1;left-=1
            else:i-=1
            k+=1
        yield (4,n,b,0,0,0,k,int(k>=n*(b+1)),int(k>=n*(b+1)-1),0,0,0,0,0)

def controls(n,slots):
    # An independent exact-cost test including a cap violation.
    at={(0,0)}
    todo=[(0,0)]
    for p,c in todo:
        for i,w,j in slots:
            if p==i and c+w<=n and (j,c+w)not in at:
                at.add((j,c+w));todo.append((j,c+w))
    return any(k==n for v,k in at)

def control(records):
    assert len(records)==241867 and all(len(q)==14 for q in records)
    old,tick0,quotes,designs,wheels=[[r for r in records if r[0]==g] for g in range(5)]
    assert list(map(len,(old,tick0,quotes,designs,wheels)))==[4165,59565,173864,4165,108]
    assert sum(r[1]for r in old)==12420 and sum(r[8].bit_count()for r in old)==2224
    assert len({r[1:4]for r in tick0})==19943 and all(r[8]==r[9]for r in tick0)
    assert not controls(1,[(0,2,0)]) and not controls(1,[(0,0,0)]) and controls(1,[(0,1,0)])
    assert all(r[7:9]==(0,1) for r in wheels)
    assert sum(t[9] for t in quotes)==436819 and sum(t[10]for t in quotes)==330795
    assert sum(t[12]for t in quotes)==122313 and sum(t[13]for t in quotes)==91131
    assert all(t[9]>=t[10]>=1 for t in quotes)
    assert [sum(t[8]for t in designs if t[1]==n and t[3]==0)for n in range(4)]==[1,2,12,200]
    assert [t[6:10]for t in designs if t[1:4]==(3,20,1)]==[(1,1,1,1)]
    assert set(sub(20))=={0,4,16,20}
    assert [m for m in sub(20) if possible(3,m)[1]==[5]]==[4]
    # A -> B; B -> A,C,B. Move the charge from BC to BA, preserving BB.
    for free,paid,top in [(10,48,507),(34,24,0)]:
        q=next(t for t in quotes if t[1:6]==(3,free,paid,0,0))
        assert q[6:9]==(0,top,top)
        assert next(t for t in tick0 if t[1:5]==(3,free,paid,1))[8]==1
    f=next(t for t in quotes if t[1:6]==(1,1,0,0,0))
    assert f[6:11]==(0,7,7,8,4)
    # The alternate suppliers can give C a yes at every budget while
    # neither supplies a yes at all budgets.
    assert 5 in possible(3,53)[0] and 6 in possible(3,53)[0]
    assert (5&6) not in possible(3,53)[0] and (5|6) in possible(3,53)[0]

card=dict(
    run='Gen 1 #020 × #030 · The borrowed receipt',date='28 Dec 2026',
    question='What if every relay has a price? Can a desk claim a receipt that has no funded source?',
    scope='One selected witness, directed supplier links, nonnegative integer charges and whole local tables. Compare unconstrained and budget-monotone tables, with and without knowing which desks have originals.',
    python='Enumerate every local solution then extend one budget level at a time. Rebuild the two Gen 1 control families and try subsets of charged edges for each graph.',
    rust='Take shortest paths from actual receipts and free cycles. Enumerate unions of downstream closures. Independently test the backward stopping time and price repairs by vertex orders.',
    shared='Desk identities, arrow direction, finite enumeration sizes, edge alphabet, one witness key and inclusion meaning of a yes. No external service or testimony is modeled.',
    finding='Both old answers can stay yes when a single charge moves from the exit to the return. C loses its unsupported yes. The exact worst backward depth is n times (budget plus one). A placement preserving every budget before knowing the sources exists iff no distinct desks can reach each other both ways.',
    breakdown='241867 records. 4165 ordinary fixed-point cases, 59565 charged starts, 173864 weighted rosters, 4165 placement comparisons and 108 sharp wheel examples.',
    limits='The paired proofs cover arbitrary finite closed desk bounds and natural charges. The small table counts are computational. A listed edge permits evidence to travel. It cannot certify receipt authenticity or historical delivery.',
    receipt='python3 -B check.py · CARD.md · inputs.json · MAP.md')

if __name__=='__main__':run(__file__,card,build,control,6)
