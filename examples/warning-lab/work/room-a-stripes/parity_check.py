"""Check the proposed k classes by integer products, interval covers,
and a second traversal. No power series or imported valuation routine.
The proposer supplies only binary subintervals and claimed orders.
"""
from functools import lru_cache
from hashlib import sha256
from pathlib import Path
import json
import sys
import parity

HERE=Path(__file__).resolve().parent
OUT=parity.ARCHIVE
ROOT,TOP,LAST=10,72,80


def require(ok,msg):
    if not ok:
        raise ValueError(msg)


def factors(a,d,m):
    # Factor the exact common power out of each X-j separately.
    data=[]
    for j in range(m+1):
        z=a-j
        shift=d
        while shift and z%2==0:
            z//=2
            shift-=1
        data.append((z,shift))
    return data


@lru_cache(2048)
def binomial(k):
    return [1]


def normalized(k,data,m):
    # For power i, every product term has to select i different slopes.
    # This omits only coefficients already divisible by 2^(m+1).
    remaining=m
    width=0
    for shift in sorted(s for z,s in data):
        remaining-=shift
        if remaining<0:
            break
        width+=1
    mask=(1<<(m+1))-1
    B=[1]+[0]*width
    F=[0]*(width+1)
    C=binomial(k)
    for j,(z,s) in enumerate(data):
        # Both the factor and the weight use this slope, even at a pole.
        w=0
        if j+s<=m and j<=k:
            while len(C)<=j:
                i=len(C)
                C.append(C[-1]*(k+1-i)//i)
            w=(C[j] << (j+s)) & mask
            if j%2:
                w=-w
        for i in range(width,0,-1):
            F[i]=(z*F[i] + (F[i-1]<<s) + w*B[i]) & mask
            B[i]=(z*B[i] + (B[i-1]<<s)) & mask
        F[0]=(z*F[0]+w*B[0]) & mask
        B[0]=(z*B[0]) & mask
    require(any(F) and all(t==0 or t==1<<m for t in F),("order",k,m))
    return F


def check_row(a,d,k,e,m,L):
    require(0<=a<1<<d and 0<=k<1<<e and 0<=L<=3,("row",a,d,k,e,m,L))
    require(m<=d*a.bit_count() and L<=a.bit_count(),("bit bound",a,d,k,e,m,L))
    data=factors(a,d,m)
    f=normalized(k,data,m)
    deg=max(i for i,z in enumerate(f) if z)
    inside=sum(s==0 for z,s in data)
    require(deg+1==inside+L,("degree",a,d,k,e,m,L,deg,inside))
    # A first or second finite difference on the whole normalized
    # polynomial. No assumption that there are only m+1 indices in F_k.
    if all(e+j-(j.bit_length()-1)+s>m for j,(_,s) in enumerate(data) if j):
        return 1
    require(all(2*e+j-2*(j.bit_length()-1)+s>m
                for j,(_,s) in enumerate(data) if j>=2),("precision",a,d,k,e,m))
    require(f==normalized(k+(1<<e),data,m),("second sample",a,d,k,e,m))
    return 2


def check():
    log=json.loads((OUT/"parity-classes.json").read_bytes())
    require(log["source"]==sha256((HERE/"parity.py").read_bytes()).hexdigest(),"proposer changed")
    counters=[0,0,0]
    def certified(a,d,b=0,e=0):
        proposed=list(parity.partition(a,d,b,e))
        # Reverse the high input bits to turn low-bit classes into intervals.
        # Check the intervals abut exactly and cover all possible extensions.
        high=max(t[1] for t in proposed)
        intervals=[]
        counters[0]+=1
        for k,p,m,L in proposed:
            require(p>=e and k%(1<<e)==b,"wrong parent class")
            low=0
            for i in range(e,p):
                low=2*low+((k>>i)&1)
            intervals.append((low<<(high-p),(low+1)<<(high-p)))
            counters[check_row(a,d,k,p,m,L)]+=1
        cursor=0
        for a0,a1 in sorted(intervals):
            require(a0==cursor and a0<a1,"missing or duplicate class")
            cursor=a1
        require(cursor==1<<(high-e),"missing final interval")
        return proposed
    # Treat the seed separately, testing even the zero address.
    high=set()
    births=set()
    for d in range(1,ROOT+1):
        for a in range(1<<d):
            for k,e,m,L in certified(a,d):
                if L==3:
                    if d<ROOT:
                        for y in (a,a+(1<<d)):
                            for z in certified(y,d+1,k,e):
                                require(z[3]!=0,"lost digit in seed")
                    else:
                        high.add((a,k,e,m,L))
                if d==ROOT and L==2 and a<=TOP*a.bit_count():
                    births.add((a,k,e,m,L))
    summary=[]
    for d in range(ROOT,LAST+1):
        require(all(z[-1]==3 for z in high) and all(z[-1]==2 for z in births),"bad state")
        counts=[d,len(high)+len(births),len(set(t[0] for t in high)),len(high)]
        require(counts==log["levels"][d-1],("frontier disagreement",counts))
        if d==TOP:
            require([list(t) for t in sorted(high)]==log["frontier"],"frontier mismatch")
        summary.append(counts)
        if d%10==0 or d>=TOP:
            print("verified",counts,flush=True)
        if d==LAST:
            break
        new=set()
        active=set()
        for a,k,e,_,_ in sorted(high):
            for y in ([a,a+(1<<d)] if d<TOP else [a]):
                for b,f,m,L in certified(y,d+1,k,e):
                    require(L>=1,("triple had child zero",d,y,b,f))
                    if L==3:
                        new.add((y,b,f,m,L))
                    if d<TOP and L==2 and y<=TOP*y.bit_count():
                        active.add((y,b,f,m,L))
        if d<TOP:
            for a,k,e,_,_ in sorted(births):
                for b,f,m,L in certified(a,d+1,k,e):
                    require(L<=2,"left increase")
                    if L==2:
                        active.add((a,b,f,m,L))
                    if L==0:
                        for t in certified(a+(1<<d),d+1,b,f):
                            if t[-1]==3:
                                new.add((a+(1<<d),*t))
        high,births=new,active
    require(not high and not births,"open branch")
    # Deliberate corruption controls.
    row=next(parity.partition(7,3))
    for bad in ((*row[:2],row[2]+1,row[3]),(*row[:3],row[3]^1)):
        try:
            check_row(7,3,*bad)
        except ValueError:
            continue
        raise ArithmeticError("bad layer accepted")
    return dict(partitions=counters[0],oneSample=counters[1],twoSamples=counters[2],
                controls="wrong order and wrong symbol rejected",levels=summary,
                inputs={p.name:sha256(p.read_bytes()).hexdigest() for p in
                        (HERE/"parity.py",Path(__file__),OUT/"parity-classes.json")})


if __name__=="__main__":
    report=check()
    file=OUT/"parity-products.json"
    if sys.argv[1:]==["--record"]:
        with file.open("x") as out:
            out.write(json.dumps(report,separators=(',',':'))+'\n')
    else:
        require(sys.argv[1:]==[] and report==json.loads(file.read_bytes()),"different run")
    print({k:v for k,v in report.items() if k!="levels"})
