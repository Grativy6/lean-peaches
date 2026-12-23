"""Necessary second cancellation on a three-one-bit address.
Positive r only. No binary word growing exponentially with q is built.
This is the search. See slope_verify.py and THREE.md for independent checks.
"""
from math import comb
from functools import lru_cache
from collections import Counter
from hashlib import sha256
from pathlib import Path
import sys,json

HERE=Path(__file__).resolve()
ROOT=HERE.parents[2]/"receipt-archives/2026-12-22-room-a-stripes"
OUT=ROOT/"slopes.json"
LIMIT=16


def need(cond,why):
    if not cond:
        raise ArithmeticError(why)


def v(x):
    if x==0:
        raise ValueError("unresolved order")
    return (x&-x).bit_length()-1


def odd(x):
    return x>>v(x)


@lru_cache(maxsize=6)
def units(p):
    P=1<<p
    w=[1]
    for i in range(1,P):
        w.append(w[-1]*(i if i%2 else 1)%P)
    need(w[-1]==1,"short factorial modulus")
    return w


def factorial(n,p):
    a=units(p)
    unit=1
    while n:
        unit=unit*a[n%(1<<p)]%(1<<p)
        n>>=1
    return unit


def binomial(n,k,p):
    need(0<=k<=n,"binomial range")
    prime=1<<p
    return factorial(n,p)*pow(factorial(k,p)*factorial(n-k,p),-1,prime)%prime


class Regular:
    def __init__(self,q,r,p):
        self.J=J=1<<r
        self.A=A=(1<<q)+J
        self.offset=J-r
        self.r=r
        self.q=q
        self.width=q+J-r+2*p+7
        M=1<<self.width
        # Include all terms i for which i+q-v(A-i) may be visible.
        last=self.width-q+self.width.bit_length()+1
        need(last<A and self.width<=A,"precision reaches pole")
        self.weights=[]
        fact=1
        for i in range(last+1):
            if i:
                fact=(-fact*odd(i))%M
            h=v(A-i)
            self.weights.append((pow(fact*odd(A-i),-1,M)<<(i.bit_count()+q-h))%M)

    def evaluate(self,k,p):
        need(p<=self.width,("eval precision",p,self.width))
        mask=(1<<p)-1
        z=self.weights[0]
        product=1
        for i in range(1,min(k+1,len(self.weights))):
            product=product*(k+1-i)&mask
            z+=product*(self.weights[i]&mask)
        return z&mask

    def lift(self,k,n,end):
        off=self.offset
        while n<end:
            width=min(end,max(n+1,2*n-self.r))
            p=width+off
            a=self.evaluate(k,p)
            c=self.evaluate(k+(1<<n),p)
            need(not a%(1<<(n+off)) and v(c-a)==n+off,"shift")
            step=(-(a>>(n+off))*pow((c-a)>>(n+off),-1,1<<(width-n)))%(1<<(width-n))
            k+=step<<n
            n=width
        need(k<1<<n and not self.evaluate(k,n+off),"final lift")
        return k

    def probe(self,b,p):
        q,r,J=self.q,self.r,self.J
        B=self.lift(b,q-J,q)
        u=v(self.evaluate(B,self.width))-self.offset
        need(u>=q and v(B-b)==q-J,"initial residue")
        top=(1<<q)+q+u
        if q>=2*J+r-1:
            need(u==2*(q-J)-r+1,"quadratic correction")
        if top%2 or top//2<72:
            return (B,u,None)
        d=top//2
        need(u+p<d-J and p<=q+r and d-q>=p and J<1<<q,"guard")
        k=self.lift(B+(1<<u),u+1,u+p)
        U=binomial(k,self.A,p)
        W=binomial(k,J,p)
        need(self.A.bit_count()+(k-self.A).bit_count()-k.bit_count()==u-J-r,"weight A")
        need(2**r==J and 1+(k-J).bit_count()-k.bit_count()==q-J-r,"weight J")
        correction=(1<<(q-r))*pow(odd(self.A),-2,1<<p)
        slope=(U+W+correction)%(1<<p)
        return (B,u,[k,U,W,p if not slope else v(slope)])


def explore(r,limit=LIMIT,verify=None):
    J=1<<r
    edge=2*J+r+limit-2
    counts=Counter()
    exceptions=[]
    extended=[]
    cases=[]
    total=0
    digest=sha256()
    for q in range(max(7,J+r),edge+1):
        initial=min(limit,q+r)
        obj=Regular(q,r,initial)
        for b in range(J):
            p=initial
            out=obj.probe(b,p)
            if out[2] is not None and out[2][-1]==p and p==limit and q+r>=20:
                extended.append([q,b])
                p=20
                out=obj.probe(b,p)
            B,u,raw=out
            total+=1
            if verify is not None:
                verify(q,r,b,B,u,raw,p)
            digest.update(f"{q} {b} {p} {out}\n".encode())
            if raw is not None:
                n=raw[-1]
                counts[n]+=1
                if n==p:exceptions.append([q,b,n])
                if n>=15 or (q,r,b)==(11,2,3):
                    cases.append([q,b,B,u,p,*raw])
    return dict(r=r,edge=edge,tests=total,counts={str(k):y for k,y in sorted(counts.items())},
                unresolved=exceptions,extended=extended,cases=cases,trace=digest.hexdigest())


def run(verify=None):
    data=[]
    for r in range(1,9):
        z=explore(r,verify=verify)
        print("r",r,z["tests"],"prefixes, highest order",max(map(int,z["counts"])),
              "unresolved",len(z["unresolved"]),flush=True)
        need(not z["unresolved"],z["unresolved"])
        data.append(z)
    return dict(scope="Even bases with 1<=r<=8, through the first stationary precision.",
                default_precision=LIMIT, rows=data,
                case_columns=["q","b","B","u","digits","allowance_word","U","W0","slope_order"],
                sha256=sha256(HERE.read_bytes()).hexdigest())


if __name__=="__main__":
    result=run()
    if sys.argv[1:]==["--record"]:
        with OUT.open('x') as f:
            f.write(json.dumps(result,indent=2)+'\n')
    else:
        need(sys.argv[1:]==[] and result==json.loads(OUT.read_bytes()),"replay changed")
