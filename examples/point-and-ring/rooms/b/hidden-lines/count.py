"""Small checks separate from Lean. Comparisons use integer products."""
from itertools import product
from math import comb,prod,log2
from collections import Counter
from random import Random


def boards(n):
    # Every forward pair in H is selected or absent. When a vertex has
    # two later H-neighbors their pair is forbidden even in P. Complete
    # P with every other allowed pair, since its weight is positive.
    rows=[0]*n
    def visit(i,high,empty):
        if i+1>=n:
            yield high,comb(n,2)-high-empty
            return
        for choices in range(1<<(n-1-i)):
            bits=choices<<(i+1)
            if bits&rows[i]:continue
            free=rows.copy()
            r=empty
            for j in range(i+1,n):
                if bits>>j&1:
                    diff=bits&~((1<<(j+1))-1)&~rows[j]
                    rows[j]|=diff
                    r+=diff.bit_count()
            yield from visit(i+1,high+bits.bit_count(),r)
            rows[:]=free
    yield from visit(0,0,0)


def split_scores():
    for n in range(1,8):
        pairs=Counter(boards(n))
        best=[]
        for m in (2,3,6,17):
            for base in [2,m+1]:
                value=max((m+2)**H*base**L for H,L in pairs)
                right=max((m+2)**(d*(n-d))*base**comb(n-d,2)for d in range(n//2+1))
                assert value==right
                if m==3:best.append(value)
        print(n,"vertices",sum(pairs.values()),"admissible high graphs. m=3 sizes",*best)


def score_hist(tuples):
    return prod(x**x for x in Counter(tuples).values())


def charge(m,t,palette,chosen):
    # Conditional bits times number of rows, exponentiated base 2.
    # Compare only integer products. The palette can have multiplicities.
    n=len(palette)
    prev=n**n
    hits=0
    num=den=1
    for b in range(t):
        cur=score_hist(row[:b+1]for row in palette)
        if chosen>>b&1 and prev>cur*(2**n):
            possible=sum(bool(row[b])and not any(chosen>>a&1 and row[a]
                         for a in range(b))for row in palette)
            assert prev<=cur*(2**n)*(m+1)**possible
            num*=prev
            den*=cur*2**n
            hits+=possible
        prev=cur
    assert hits<=n and num<=den*(m+1)**n


def compatible(m,row,mask):
    # Can one choice suppress all initial legs selected by this exit column?
    return any(not any(w and w!=h and mask>>i&1 for i,w in enumerate(row))
               for h in range(1,m+1))


def charges():
    m,t=2,2
    count=0
    for mask in (1,2,3):
        U=[p for p in product(range(m+2),repeat=t) if compatible(m,p,mask)]
        for bits in range(1,2**len(U)):
            charge(m,t,[x for i,x in enumerate(U) if bits>>i&1],mask)
            count+=1
    print(count,"nonempty compatible palette and support pairs at m=t=2")
    rng=Random(932)
    for _ in range(1000):
        t=rng.randrange(3,15)
        m=rng.randrange(2,7)
        mask=rng.randrange(1,2**t)
        K=[]
        for i in range(rng.randrange(1,60)):
            name=rng.randrange(1,m+1)
            K.append(tuple(rng.choice([0,name]) if mask>>j&1 else rng.randrange(m+2)
                           for j in range(t)))
        charge(m,t,K,mask)
    print("1000 weighted prefix tests with repeated rows, 3 to 14 positions")


def switches():
    for m in (2,3,4):
        for l in range(1,8):
            words=Counter()
            for x in product(range(m+1),repeat=l):
                t=[v for v in x if v]
                words[sum(a!=b for a,b in zip(t,t[1:]))]+=1
            calc=Counter({0:1})
            for h in range(1,l+1):
                for a in range(h):
                    calc[a]+=comb(l,h)*m*comb(h-1,a)*(m-1)**a
            assert words==calc
        print(m,"names, first-leg suppression count checked through length 7")


if __name__=="__main__":
    split_scores()
    charges()
    switches()
    for m in [2,3,4,5,17,137]:
        w=log2(m+2)
        for v in [1,log2(m+1)]:
            x=w/(2*w-v)
            print(m,"baseline",f"{v:.8f}","left",f"{x:.9f}",
                  "leading",f"{w*w/(4*w-2*v):.9f}","typical switches",(f"{x*(m-1)/(m+1):.9f}" if v>1 else "one change"))
