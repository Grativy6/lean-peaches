"""A separate control for the written second-interval argument.
No functions from outer_square.py are used. Compute the coefficient by
two finite recurrences, reduce every odd root to one class modulo four,
and use exact rational binomial values on the surviving inputs.
"""
from fractions import Fraction as F
from math import comb
from hashlib import sha256
from pathlib import Path
import json,sys

HERE=Path(__file__).resolve().parent
R=HERE.parents[1]/'receipt-archives/2026-12-22-room-a-stripes'
SOURCE=R/'outer-square.json'
TARGET=R/'outer-replay.json'


def demand(value,reason):
    if not value:raise ArithmeticError(reason)


def valuation(n):
    demand(n!=0,'expected nonzero')
    return (n&-n).bit_length()-1


def prices(p):
    c=2**p
    top=8*c-2
    partial=[F(0)]
    for q in range(1,top+1):
        partial.append(partial[-1]+F(2**q,q))
    h=A=F(0)
    for i in range(1,2*c):
        if i>=c:
            high=2**i*partial[top-i]
            even=c*(h-A-partial[top]+high)
            change=2*i*partial[top-1]-(i-1)*partial[top]-high
            odd=c*(h-1-(A-1+change)/(i+1)+F(2**i,(i+1)**2))
            yield i,even,odd
        h+=F(1,i)
        A=2*A+F(2,i)


def lift(C,last):
    # For a unit C congruent to 1 modulo eight there is exactly
    # one solution r=1 mod 4 below 2^(last-1). The other sign
    # and the free top bit supply all remaining representatives.
    if C%8!=1:return None
    r=1
    for bit in range(3,last):
        if (r*r*C-1)%(2**(bit+1)):r+=2**(bit-1)
    demand((r*r*C-1)%2**last==0 and r%4==1 and r<2**(last-1),'lift')
    return r


def candidate(p,b,i,m,u):
    S=i+1 if b else 1
    k=b+2**m*(2**(m-p)+u)
    a=i+2**(m+i)*u//S
    demand(S*(a-i)==2**(m+i)*u and a<=k and u%2,'address')
    length=4*m-p+2
    value=sum(F((-2)**j*comb(k,j),a-j) for j in range(length+1))
    paid=valuation(value.numerator)-valuation(value.denominator)
    demand(paid<2*m,'second calculation has a survivor')
    return [p,b,i,m,u,paid]


def replay():
    old=json.loads(SOURCE.read_bytes())
    demand(old['through']==511,'window')
    expected=[]
    codes={}
    tested=0
    for p in range(4,9):
        c=1<<p
        first,beyond=max(c,28),2*c
        last=beyond-1-3*p-10
        for i,even,odd in prices(p):
            for b,term in enumerate([even,odd]):
                demand(term.denominator%2==1,'denominator')
                C=(term.numerator*pow(term.denominator,-1,2**last))%2**last
                codes[p,b,i]=C
                tested+=beyond-first
                root=lift(C,last)
                if root is None:continue
                S=i+1 if b else 1
                # Work downwards in m from one lift instead of
                # traversing all the lifts at every width.
                for m in range(beyond-1,first-1,-1):
                    scale=2**(m-3*p-11)
                    for sign in [1,-1]:
                        u=(sign*root)%scale
                        while (2**i-S)*u < S*2**(m-p):
                            if (2**(m+i)*u)%S==0:expected.append(candidate(p,b,i,m,u))
                            u+=scale
    demand(sorted(expected)==sorted(old['examples']),'candidate list')
    demand(len(expected)==old['totals']['actualAddresses'] and tested==old['totals']['triples'],'scope')
    digest=sha256()
    for (p,b,i),C in sorted(codes.items()):
        digest.update(f'{p} {b} {i} {C:x}\n'.encode())
        for row in sorted(y for y in expected if y[:3]==[p,b,i]):
            demand(row[5]<2*row[3],'price')
    # The full transcript interleaves addresses in the first search's
    # lifting order. Reconstruct that order only after list comparison.
    joined=sha256()
    for (p,b,i),C in sorted(codes.items()):
        joined.update(f'{p} {b} {i} {C:x}\n'.encode())
        for item in old['examples']:
            if item[:3]==[p,b,i]:joined.update((str(item)+'\n').encode())
    demand(joined.hexdigest()==old['transcript'],'coefficient transcript')
    return dict(scope='Independent arithmetic replay, same written reduction.',coefficients=len(codes),
        triples=tested,addresses=len(expected),highestM=max(x[3] for x in expected),
        minimumShortfall=min(2*x[3]-x[5] for x in expected),coefficientDigest=digest.hexdigest(),
        sha256={str(f.relative_to(HERE.parents[1])):sha256(f.read_bytes()).hexdigest()
                for f in [Path(__file__),SOURCE]})


if __name__=='__main__':
    report=replay()
    if sys.argv[1:]==['--record']:
        with TARGET.open('x') as f:f.write(json.dumps(report,indent=2)+'\n')
    elif not sys.argv[1:]:demand(json.loads(TARGET.read_bytes())==report,'record')
    else:demand(sys.argv[1:]==['--probe'],'usage')
    print(report)
