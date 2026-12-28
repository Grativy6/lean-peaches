"""Delete the occupied slice. Plan from completed batches, never from
a reply in the same batch. Compare the installed list to a fresh pair."""
from collections import Counter,defaultdict
from itertools import combinations
from functools import cache
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from compare import run
def truth(i,b):
    a=(1,16,32)[i]
    r=[x for x in range(66) if x not in (a,65-a)]
    return set(r[:b]+r[b+17:])

RACK=(1,32,33,64,18,20,22,24,26,28,30,35,37,39,41,43,45,47)
WORLD=[(i,b,truth(i,b))for i in range(3)for b in range(48)]
JOBS=[w for w in range(67)if w not in (16,49)]
def branch(s):return 2*int(16 in s)+int(49 in s)
def mask(js):return sum(1<<RACK.index(x)for x in js)
def address(k):return 34+k if k%2 else 16+k
def run_case(r,s,w):
    code=branch(s)
    batches=[]
    def ask(qs):
        assert qs and not set(qs)&{x for old in batches for x,y in old}
        v=tuple((x,(x in s)^(x==w))for x in qs)
        batches.append(v)
        return [b for x,b in v]
    if code==0:return 1,batches
    if code!=3:
        def q(j):return j if code==1 else 65-j
        a,b,c,*extra=ask([q(x)for x in ([33,64,18,32,1]if r==1 else [33,64,18])])
        if a!=b:return int(b)*2,batches
        d=extra[int(not c)] if extra else ask([q(32 if c else 1)])[0]
        return 2*int(c!=d),batches
    starts=[None,[(1,14)],[(4,3),(1,3)],[(8,1),(3,2),(1,2)],[(8,1),(4,1),(2,1),(1,1)]]
    l,h=0,14
    for j,(step,k) in enumerate(starts[r]):
        if l==h:break
        cuts=[l+u*step for u in range(1,k+1)if l+u*step<=h]
        replies=ask(([]if j else [1,64])+[address(u)for u in cuts])
        if not j:
            x,y,*replies=replies
            if x==y:return int(x)*2,batches
        amount=0
        for e,b in zip(cuts,replies):
            if b==(e%2):break
            amount+=1
        l+=amount*step
        h=min(h,l+step-1)
    assert l==h
    return 2*(l%2),batches

@cache
def limits(r,n,e):
    if r==1:return 0 if n+e==0 else max(1,n+min(e,2)-1)
    return max([1]+[(k+1)*limits(r-1,n-m,e+(m-k))for m in range(n+1)for k in range(m+1)])
def build():
    for r in range(1,5):
        stages=[]
        worlds=Counter()
        starts=defaultdict(set)
        target={}
        for i,b,s in WORLD:
            for w in JOBS:
                out,bs=run_case(r,s,w)
                asked=heard=0
                for j,batch in enumerate(bs):
                    nx=mask(x for x,_ in batch)
                    seen=mask(x for x,y in batch if y)
                    before=(branch(s),asked,heard)
                    assert target.setdefault(before,nx)==nx
                    asked|=nx;heard|=seen
                    key=(branch(s),asked,heard)
                    worlds[key]+=1;starts[key].add((i,b))
                    stages.append(((1,r,i,b,w,j),key,len(batch),nx,seen))
                yield 0,r,i,b,w,0,branch(s),out,len(bs),asked.bit_count(),asked,heard
        for p,key,t,m,a in stages:
            labels={i for i,b in starts[key]}
            yield *p,t,m,a,worlds[key],len(starts[key]),sum(1<<i for i in labels)
    for j,q in enumerate(RACK):
        missed=[]
        for (i,b,s),(k,c,t)in combinations(WORLD,2):
            if i==k or branch(s)!=branch(t):continue
            diff=((s^t)&set(RACK))-{q}
            if len(diff)<=2:
                assert len(diff)==2
                missed.append((48*i+b,48*k+c,branch(s),*sorted(diff)))
        yield 2,j,0,0,0,0,*min(missed),len(missed)
    for r in range(1,5):
        for n in range(17):
            yield 3,r,n,0,0,0,*(limits(r,n,e)for e in range(3)),*(int(limits(r,n,e)>=15) for e in range(3))

def control(rows):
    print('Stages',sorted(Counter(x[0]for x in rows).items()))
    runs=[x for x in rows if x[0]==0]
    phases=[x for x in rows if x[0]==1]
    assert len(runs)==37440 and len(phases)==sum(x[8] for x in runs)
    assert all(x[2]==x[7] and x[8]<=x[1] and x[9]==x[10].bit_count() for x in runs)
    for r,price in enumerate([16,8,7,6],1):
        group=[x for x in runs if x[1]==r]
        costs=[max(x[9]for x in group if x[6]==j) for j in range(4)]
        assert costs==[0,5 if r==1 else 4,5 if r==1 else 4,price]
        assert max(x[8] for x in group)==r
        union=0
        for x in group:union|=x[10]
        assert union==(1<<18)-1
        print('PASS rounds',r,'worst ordinary counts by protected branch',costs,'positions used',union.bit_count())
        print('Ordinary counts and cases',sorted(Counter(x[9]for x in group).items()))
    assert [limits(1,15,0),limits(2,7,0),limits(3,6,0)]==[14,12,12]
    print('PASS capacity at one less than the budget is 14, 12 and 12 for one to three rounds.')
    # Compare fixed worlds with one plausible permanent address wrong in each.
    for q in (x for x in rows if x[0]==2):
        a,b,k,j,t,total=q[6:]
        A= WORLD[a][2];B=WORLD[b][2]
        assert branch(A)==branch(B)==k and a//48!=b//48 and total>0
        assert ((A^{j})^(B^{t}))&set(RACK)=={RACK[q[1]]}
    print('PASS all 18 omissions have explicit indistinguishable transcripts.')
    # The timing control. Simultaneous means the first request cannot
    # peek at the end replies, even when the actual run was easy.
    x=truth(0,22)
    p=run_case(4,x,66)
    u=run_case(4,x,1)
    assert [q[0] for q in p[1][0]]==[q[0] for q in u[1][0]]==[1,64,24]
    assert (len(p[1]),len(u[1]))==(1,4)
    print('CONTROL A22 with a fault at 1 changes later batches, never the first three addresses.')
    assert run_case(4,x^({1,64}),66)[0]==2
    print('CONTROL A22 with both ends wrong is reported as C, outside the allowance.')
card=dict(run='Gen 1 #064 · How many rounds?',date='28 Dec 2026',
 question='How many questions must go out in a batch? How many ordinary positions have to be available beforehand?',
 scope='Read 16 and 49 reliably, with one other physical address allowed to be wrong throughout. Identify the original letter. Only completed batches may inform a later request.',
 python='Delete occupied entries. Run forward with interval strides. Group actual prefix observations and count histories. Check the same earlier replies always give the same next batch.',
 rust='Use occupied ranks, filter possible breakpoints, and count explanations from the received masks. Count each exposed address once per transcript.',
 shared='Three missing pairs and 17-entry cut, protected pair, one fixed fault, intended answer and the batch designs under test. Both use the same original eighteen positions.',
 finding='Worst ordinary queries for one through four batches are 16, 8, 7, 6. Six is final. Every design needs 18 available ordinary addresses before the trusted answers.',
 breakdown='37,440 trials, 25,708 nonempty batches, 18 missing-address controls and 68 capacity rows.',
 limits='Worst-case round and query guarantees. No measured latency. Counts of remaining explanations are computational. Another fault policy or a different question changes the game.',
 receipt='python3 -B check.py · inputs.json · CARD.md')
if __name__=='__main__':run(__file__,card,build,control,6)
