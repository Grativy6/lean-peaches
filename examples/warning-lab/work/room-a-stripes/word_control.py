"""Finite exercise of WordCriterion. This script is outside the proof.

Compute the resultant by fraction-free elimination. For each bit of the
binomial sum, keep all successful words of length floor(log2 k) + bits.
The workshop's pulse identity guarantees this period. Validate the final
representatives with ordinary binomial coefficients, then count the distinct
q-bit addresses. Also run the literal definition for k through four.
"""
from pathlib import Path
import hashlib, json, sys
from math import factorial,comb

def coefficients(k):
    f=b=[1]
    for j in range(k):
        b=[u-j*v for u,v in zip([0]+b,b+[0],strict=True)]
        f=[u+(j+1)*v for u,v in zip(b,f+[0],strict=True)]
    return f

def resultant(f):
    k=len(f)-1
    g=[i*f[i] for i in range(1,k+1)]
    rows=[]
    for h,count in [(f,k-1),(g,k)]:
        rows.extend([0]*j+h[::-1]+[0]*(count-1-j) for j in range(count))
    n=len(rows)
    prev=sign=1
    for i in range(n-1):
        if not rows[i][i]:
            pick=next(j for j in range(i+1,n) if rows[j][i])
            rows[i],rows[pick]=rows[pick],rows[i]
            sign=-sign
        pivot=rows[i][i]
        for j in range(i+1,n):
            for t in range(i+1,n):
                q,r=divmod(rows[j][t]*pivot-rows[i][t]*rows[j][i],prev)
                if r:raise ArithmeticError("inexact determinant update")
                rows[j][t]=q
        prev=pivot
    return sign*rows[-1][-1]

HERE=Path(__file__).resolve().parent
OUT=HERE.parents[1]/"receipt-archives/2026-12-22-room-a-stripes/word-control.json"
CENSUS=HERE.parent/"claim-window-roots/census.txt"


def valuation(z):
    if not z:
        raise ArithmeticError("zero in order calculation")
    return (z&-z).bit_length()-1


def require(ok,msg):
    if not ok:
        raise ArithmeticError(msg)


def example(k):
    f=coefficients(k)
    res=resultant(f)
    q=valuation(res)+1
    m=k.bit_length()-1
    v=valuation(factorial(k))
    precision=2*q-v
    length=m+precision
    require(0<q<=length<=2*q and precision>=0,"exercise range")
    def matches(x,mask):
        t=0
        for a in reversed(f):
            t=(t*x+a)&mask
        return t==0
    def original(x):
        return (factorial(k)*sum(comb(x,i) for i in range(k+1)))%(1<<(2*q))==0
    words=list(range(1<<m))
    for b in range(precision):
        mask=(1<<(v+b+1))-1
        words=[z for x in words for z in (x,x+(1<<(m+b))) if matches(z,mask)]
        require(0<len(words)<=100000,("incomplete",k,b))
    require(all(original(x) for x in words),"binomial value")
    raw=len(words)<<(2*q-length)
    addresses=sorted({x%(1<<q) for x in words})
    if k<=4:
        brute=[x for x in range(1<<(2*q)) if original(x)]
        require(len(brute)==raw and sorted({x%(1<<q) for x in brute})==addresses,"literal test")
    return dict(k=k,resultant=res,q=q,deadline=2*(m+q),periodBits=length,
                raw=raw,distinct=len(addresses),addresses=addresses)


def run():
    rows=[example(k) for k in range(1,18)]
    census={int(a):int(c) for a,c,_,u,_ in
            (r.split() for r in CENSUS.read_text().splitlines()) if int(u)==0}
    require(all(z['distinct']==census[z['k']] for z in rows[1:]),"census")
    require(rows[2]['raw']==17 and rows[2]['addresses']==[23,106,127],"three")
    require(rows[13]['raw']==15360 and rows[13]['distinct']==12,"fourteen")
    return dict(rows=rows,inputs={p.name:hashlib.sha256(p.read_bytes()).hexdigest()
                                 for p in (CENSUS,Path(__file__))})


if __name__=="__main__":
    report=run()
    if sys.argv[1:]==["--record"]:
        with OUT.open("x") as out:
            out.write(json.dumps(report,indent=2)+"\n")
    else:
        require(sys.argv[1:]==[] and report==json.loads(OUT.read_bytes()),"record differs")
    print("PASS k=1..17, literal checks at 1..4, completed census 2..17")
    for k in (3,14):
        z=report["rows"][k-1]
        print("k",k,"q",z["q"],"raw",z["raw"],"distinct",z["distinct"])
