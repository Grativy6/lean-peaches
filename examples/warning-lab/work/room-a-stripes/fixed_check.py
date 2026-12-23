"""Finite controls for FIXED-SAMPLE.md. Recompute a complete degree-96
coefficient, including the near factor. Check rational interval endpoints
using strict integer comparisons. No proof exports enter these calculations.
"""
from fractions import Fraction as F
from pathlib import Path
from hashlib import sha256
from math import comb,factorial
import json,sys

HERE=Path(__file__).resolve().parent
OUT=HERE.parents[1]/'receipt-archives/2026-12-22-room-a-stripes/fixed-order.json'


def require(ok,what):
    if not ok:
        raise ArithmeticError(what)


def order(v):
    if not v:
        return None
    return (v.numerator&-v.numerator).bit_length()-(v.denominator&-v.denominator).bit_length()


def coefficient(b,e):
    # A small auxiliary curve, V=e X^2. Its role is to stress the
    # finite interpolation argument, independently of the actual seeds.
    i,sigma,d,n=4,4,7,96
    chosen=i+2**d
    K=[b,1+b*i,2**sigma*e]
    f=[1]+[0]*n
    total=F(0)
    data=[]
    checks=[]
    digest=sha256()
    for j in range(389):
        scale=F((-2)**j,factorial(j))
        if j==i:
            term=f[n]*scale
        else:
            # Coefficients of the truncated geometric expansion.
            r=F(2**sigma,j-i)
            term=-r*sum(f[k]*r**(n-k-1) for k in range(n))*scale
            if order(j-i)>sigma:
                x=(j-i)//(2**sigma)
                arg=K[0]+x*(K[1]+x*K[2])
                principal=-F((-2)**j*comb(arg,j),x**n)
                diff=order(term-principal)
                require(diff is None or diff>=0,'principal error')
                if j==chosen:
                    price=order(principal)
                    correction=arg-b-(1+b*i)*x
                    require((e==0 and price is None and not correction) or
                            (e and order(correction)==2*d-sigma+order(e)),'near factor')
        v=order(term)
        if v is not None:
            data.append((v,j))
        total+=term
        if j in (chosen-1,chosen,chosen+1,260,388):
            checks.append([j,order(total)])
        digest.update(f'{j} {v}\n'.encode())
        g=[0]*(n+1)
        for a,c in enumerate(f):
            for idx,w in enumerate(K):
                if a+idx<=n:
                    g[a+idx]+=c*(w-(j if idx==0 else 0))
        f=g
    data.sort()
    if e:
        require(data[0]==(price,chosen) and data[1][0]>price,'unique winner')
        require(all(v==price for j,v in checks if j>=chosen),'stable coefficient')
    else:
        require(all(v>=0 for v,j in data),'vanishing quadratic term')
    return dict(start=b,quadratic=e,principalOrder=price,lowTerms=[list(x) for x in data[:4]],
                cumulativeOrders=checks,transcript=digest.hexdigest())


def interval(m,a,d):
    # Integer t in 1..2^(m-1) with 2m |dt-a 2^m| < 2^m.
    Q=2**m
    radius=(Q-1)//(2*m)
    lo=max(1,-((radius-a*Q)//d))
    hi=min(Q//2,(a*Q+radius)//d)
    def inside(t):
        return 1<=t<=Q//2 and 2*m*abs(d*t-a*Q)<Q
    require(lo<=hi and inside(lo) and inside(hi) and not inside(lo-1) and not inside(hi+1),
            'strict edges')
    left=min(hi,(a*Q)//d)
    require(lo<=left and d*left<=a*Q<d*(left+1),'left limit')
    return lo,left,hi


def run():
    tests=[coefficient(b,e) for b in (0,1) for e in (0,1,2)]
    digest=sha256()
    count=0
    panels=[]
    for m in (28,31,32,91,127,128,511,512,1024,2048):
        for d in range(2,257):
            for a in sorted({1,d//2}):
                lo,left,hi=interval(m,a,d)
                digest.update(f'{m} {a} {d} {lo} {left} {hi}\n'.encode())
                count+=1
        for a,d in [(1,3),(1,4),(17,101),(8192,65535)]:
            lo,left,hi=interval(m,a,d)
            panels.append([m,a,d,str(lo),str(left),str(hi)])
    return dict(scope='Auxiliary coefficient and arithmetic boundary controls only.',
        degree=96,chosen=132,coefficients=tests,windows=count,
        columns=['m','a','d','first','lastOnLeft','last'],panels=panels,
        transcript=digest.hexdigest(),
        sha256={str(Path(__file__).relative_to(HERE.parents[1])):sha256(Path(__file__).read_bytes()).hexdigest()})


if __name__=='__main__':
    result=run()
    if sys.argv[1:]==['--record']:
        with OUT.open('x') as f:
            f.write(json.dumps(result,indent=2)+'\n')
    elif not sys.argv[1:]:
        require(json.loads(OUT.read_bytes())==result,'changed')
    else:
        require(sys.argv[1:]==['--probe'],'usage')
    print(result['windows'])
    for row in result['coefficients']:
        print(row['start'],row['quadratic'],row['lowTerms'][:2],row['cumulativeOrders'])
