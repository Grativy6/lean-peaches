"""Worst-case OneTotal strategy for at most one, two or three feedback rounds.
Use one reported total b. Each question acts on the original hidden split.
No physical measurement is changed by this simulation.
"""
from functools import lru_cache
from collections import defaultdict
from argparse import ArgumentParser


def cutoff(n):
    if n is None:
        return 0
    return max(t for t in range(401) if (n+1)*21747000*t<=(995499-150*t)**2)


def groups(b,t):
    classes=defaultdict(list)
    L=t//2+1
    gap=max(0,(b-t+1)//2-L-1)
    for d in range(b//2+1):
        i=0 if b<=t else d-min(max(0,d-L),gap)
        classes[i].append(d)
    return list(classes.values())


def shape(b,t):
    if b<=t:
        return 1,1
    l=t//2+1
    raw=(b-t+1)//2
    return b//2+1-max(0,raw-l-1),min(raw,l+1)


@lru_cache(maxsize=None)
def span(d,q,h):
    """Capacity on one consecutive run, then size of the first batch."""
    if d==0 or q==0:
        return 1,0
    assert 1<=d<=3
    best=0,0
    for p in range(1,q+1):
        a=span(d-1,q-p,h)[0]
        b=two(d-1,q-p,h)[0]
        n=(p+1)*a if p*a<h else (2*p-1)*a+b
        if n>best[0]:
            best=n,p
    return best


@lru_cache(maxsize=None)
def two(d,q,h):
    """Total capacity in two separated runs. The construction balances them."""
    if d==0 or q==0:
        return 1,0
    if d==1:
        return 2*q,q
    assert d==2
    best=0,0
    for p in range(1,q+1):
        a=span(1,q-p,h)[0]
        b=two(1,q-p,h)[0]
        n=(2*p-2)*a+2*b
        if n>best[0]:
            best=n,p
    return best


def price(m,h,d):
    q=0
    while span(d,q,h)[0]<m:
        q+=1
    return q


def single(b,t,h,k):
    return (t+2-2*k,b) if k<=t//2+1 else (b,k-h)


def proposal(b,t,l,r=None):
    """Realize a cut or a pair of cuts. Clip virtual padding off the clock."""
    m,h=shape(b,t)
    cuts=[x for x in (l,r) if x is not None and 0<x<m]
    if not cuts:
        return None
    if len(cuts)==1:
        return single(b,t,h,cuts[0])
    assert r-l>=h
    u,v=t+2-2*l,r-h
    assert u>=0 and v>=0 and u+2*v>t
    return u,v


def schedule(xs,h,d,q):
    """Return virtual cuts, with None for a single cut.
    xs is sorted. Answers may have removed positions from the virtual layout.
    """
    left,right=xs[0],xs[-1]
    size,p=span(d,q,h)
    if right-left+1<=size:
        a=span(d-1,q-p,h)[0]
        b=two(d-1,q-p,h)[0]
        if p*a<h:
            return p,[(left+i*a,None) for i in range(1,p+1)]
        if a==b:
            return p,[(left+i*a,left+(i+p)*a) for i in range(1,p)]+[(left+p*a,None)]
        assert b%2==0
        first=left+b//2
        return p,[(first+i*a,first+(i+p)*a) for i in range(p)]
    # The tails of a larger layout share one answer. Pad only at the outside.
    size,p=two(d,q,h)
    assert size%2==0
    half=size//2
    split=next(j for j in range(1,len(xs)) if
               xs[j-1]-left+1<=half and right-xs[j]+1<=half and xs[j]-xs[j-1]-1>=h)
    l=xs[split-1]+1-half
    r=xs[split]
    if d==1 or p==q:
        return p,[(l+i,r+i) for i in range(1,p)]+[(r,None)]
    a=span(1,q-p,h)[0]
    return p,[(l+q-p+i*a,r+q-p+i*a) for i in range(p)]


def menu(b,t,xs,rounds,budget):
    """Each batch is specified before receiving any answer from that batch."""
    _,h=shape(b,t)
    if len(xs)<=2**min(rounds,budget):
        return [single(b,t,h,xs[len(xs)//2])],1
    p,cuts=schedule(xs,h,rounds,budget)
    tests=[]
    # A short final branch can fit within a block of a padded layout.
    # Omit tests that give everyone in the branch the same answer.
    for l,r in cuts:
        if not any(l<=i and (r is None or i<r) for i in xs):
            continue
        if xs[0]>=l and (r is None or xs[-1]<r):
            continue
        tests.append(proposal(b,t,l,r))
    if not tests:
        assert rounds>1 and budget>p
        return menu(b,t,xs,rounds-1,budget-p)
    assert len(tests)<=p and None not in tests
    return tests,p


def reply(b,t,d,query):
    u,v=query
    return min(b-2*d,u)+2*min(d,v)<=t


def run(b,t,d,rounds):
    blocks=groups(b,t)
    m,h=shape(b,t)
    assert m==len(blocks)
    xs=list(range(m))
    budget=price(m,h,rounds)
    print("classes",m,"gap",h,"worst-case budget",budget,"rounds",rounds)
    while len(xs)>1:
        assert rounds>0 and budget>0
        tests,p=menu(b,t,xs,rounds,budget)
        result=[reply(b,t,d,test) for test in tests]
        xs=[i for i in xs if [reply(b,t,blocks[i][0],test) for test in tests]==result]
        print("ask",tests,"reply","".join("Y" if x else "N" for x in result),
              "remaining classes",len(xs))
        rounds-=1
        budget-=p
    print("remaining original turns",blocks[xs[0]])
    assert d in blocks[xs[0]]


if __name__=="__main__":
    a=ArgumentParser()
    a.add_argument("--bill",type=int,default=137)
    a.add_argument("--cap",default="1504",help="nonnegative count or none")
    a.add_argument("--turn",type=int,default=30)
    a.add_argument("--rounds",type=int,choices=[1,2,3],default=3)
    x=a.parse_args()
    cap=None if x.cap.lower()=="none" else int(x.cap)
    if not 0<=2*x.turn<=x.bill or cap is not None and cap<0:
        a.error("check total, turn, cap")
    run(x.bill,cutoff(cap),x.turn,x.rounds)
