"""After the wide-gap reduction test a finite precision of the ordinary CDF.
The upper half is checked independently by reflection at the endpoints
through r=12. The formula and its precision limits are in THREE.md.
"""
from hashlib import sha256
from math import comb
from functools import lru_cache
from pathlib import Path
import json,sys

HERE=Path(__file__).resolve()
OUT=HERE.parents[2]/"receipt-archives/2026-12-22-room-a-stripes/wide.json"


def need(ok,msg):
    if not ok:
        raise ArithmeticError(msg)


def v(x):
    return (x&-x).bit_length()-1 if x else 1000


def layer(l,n,h,p):
    # Products over odd denominators <= n at order l. At high orders
    # all cross terms vanish. Sum odd inverses over short periods.
    cnt=(n+1)//2
    if not cnt or not h:
        return 1
    mod=1<<p
    if l*2>=p:
        m=p-l
        period=1<<(m-1)
        # Inversion permutes all odd residues. Their full sum is period^2.
        b,r=divmod(cnt,period)
        sm=b*period**2+sum(pow(2*i+1,-1,1<<m) for i in range(r))
        return (1+((sm*h)<<l))%mod
    return terms(cnt,h%(1<<(p-l)),l,p)


@lru_cache(25000)
def terms(n,h,l,p):
    z=1
    for i in range(n):
        z=z*(1+(h<<l)*pow(2*i+1,-1,1<<p))%(1<<p)
    return z


def column(z,t,x,p):
    # C(2^(p-1)*2^t*z+x,2^(p-1)) / 2^t, reduced modulo 2^p.
    mod=1<<p
    num=-z
    den=1
    for l in range(1,p):
        c=x>>(p-1-l)
        num=num*layer(l,c,z<<t,p)*layer(l,(1<<l)-1-c,-(z<<t),p)%mod
        den=den*layer(l,c,-1,p)%mod
    return num*pow(den,-1,mod)%mod


def screen(z,x,p):
    # The formal t>=p-1 value is -zE. For a smaller t, its first
    # differing digit from -1 must be exactly t+1.
    mod=1<<p
    base=column(z,p-1,x,p)
    w=v((1+base)%mod)
    if w>=p:
        return None
    t=w-1
    if t%2:
        return ("parity",w)
    actual=(1+column(z,t,x,p))%mod
    if not actual:
        return None
    return (t,v(actual))


def resolve(r):
    J=1<<r
    M=J//2
    maxp=2*r-1
    mod=1<<maxp
    # Start at the middle, then walk toward b=0.
    next_value=comb(J,M)
    S=((1<<J)-next_value)//2
    W=1
    trace=sha256()
    escalated=[]
    unresolved=[]
    maxorder=0
    for s in range(1,M+1):
        b=M-s
        z=W*pow(S,2,mod)%mod
        n=16
        x=S>>(J-n+1)
        ans=screen(z%(1<<n),x,n)
        if ans is None:
            n=maxp
            x=S>>(J-n+1)
            ans=screen(z,x,n)
            escalated.append([b,n,ans])
        if ans is None:
            unresolved.append(b)
        else:
            maxorder=max(maxorder,ans[1])
        if r<=12:
            # A surviving mirrored test must also survive on the lower side.
            # Check all t up to the active precision modulo the same power.
            y=(1<<(n-1))-1-x
            for t in range(0,n+1,2):
                need((column(-z,t,y,n)-column(z,t,x,n))%(1<<n)==0,("mirror",r,b,t))
        trace.update(f"{b} {z} {x} {n} {ans}\n".encode())
        next_value=next_value*(M-s+1)//(M+s)
        S-=next_value
        if s<M:
            diff=M*M-s*s
            W=(W+((2*M*M)>>v(diff))*pow(diff>>v(diff),-1,mod))%mod
    need(S==0,"incomplete central walk")
    return dict(r=r,J=J,lower=M,highest_order_tested=maxorder,extra=escalated,
                unresolved=unresolved,trace=trace.hexdigest())


def run():
    tests=0
    for z in [1,3,5,9,17]:
        for p in [4,6,8]:
            for t in [0,2,4,7]:
                for x in [0,1,1<<(p-2),(1<<(p-1))-1]:
                    n=(z<<(p-1+t))+x
                    value=comb(n,1<<(p-1))
                    need(v(value)==t and (value>>t)%(1<<p)==column(z,t,x,p),"direct test")
                    tests+=1
    samples=[]
    for r in range(9,16):
        a=resolve(r)
        samples.append(a)
        print(r,a["highest_order_tested"],len(a["extra"]),a["unresolved"][:8],flush=True)
    return dict(scope="Wide q only, q>=2*2^r+r-1. The universal reduction is written, outside this computation.",
                tests=tests,rows=samples,source=sha256(HERE.read_bytes()).hexdigest())


if __name__=="__main__":
    result=run()
    if sys.argv[1:]==["--record"]:
        with OUT.open("x") as f:f.write(json.dumps(result,indent=2)+"\n")
    else:
        need(sys.argv[1:]==[] and json.loads(OUT.read_bytes())==json.loads(json.dumps(result)),"changed inputs")
