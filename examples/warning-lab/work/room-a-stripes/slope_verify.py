"""Check the three-bit-address obstruction independently of the probe arithmetic.
Verify proposed input words by a denominator-cleared Horner recurrence and
the odd units by grouping the binomial product in equal-order layers.
"""
from pathlib import Path
from math import comb, factorial
from fractions import Fraction as F
from hashlib import sha256
from functools import lru_cache
import json,sys
import slope_probe as proposals

HERE=Path(__file__).resolve()
OUT=proposals.OUT.with_name("slopes-checked.json")


def require(h,where):
    if not h:
        raise ArithmeticError(where)


def val(n):
    require(n!=0,"zero")
    return (abs(n)&-abs(n)).bit_length()-1


def inverse_odd(a,p):
    return pow(a>>val(a),-1,1<<p)


@lru_cache(3)
def horner(q,r):
    J=1<<r
    A=(1<<q)+J
    L=J+60
    guard=q+J-r+47
    require(L<A and guard<A and L+1+q-((L+1).bit_length()-1)>=guard,"short tail")
    normal=val(factorial(L))
    M=1<<(normal+guard)
    mul=1
    a=[]
    for i in range(L,-1,-1):
        gap=A-i
        a.append((mul*inverse_odd(gap,normal+guard)<<(q-val(gap)))%M)
        mul*=max(1,i)
    def order(k,bits):
        require(bits<=guard,"precision")
        z=0
        mask=(1<<(normal+bits))-1
        for i,c in enumerate(a):
            z=(c-2*(k-L+i)*z)&mask
        return val(z)-normal if z else bits
    return order


@lru_cache(10)
def odd_reciprocals(p):
    # Upper product layers reduce to sums of odd inverses.
    mask=(1<<p)-1
    acc=[0]
    for i in range(1,1<<(p-1),2):
        acc.append((acc[-1]+pow(i,-1,1<<p))&mask)
    return acc


def layer_product(l,top,u,p):
    n=(top+1)//2
    if not n:
        return 1
    if 2*l>=p:
        return 1+((u*odd_reciprocals(p)[n])<<l)
    return short_product(l,n,u% (1<<(p-l)),p)


@lru_cache(20000)
def short_product(l,n,u,p):
    z=1
    mask=(1<<p)-1
    for i in range(1,n*2,2):
        z=z*(1+(u<<l)*pow(i,-1,1<<p))&mask
    return z


def unit_choice(n,q,p):
    # Return C(n,2^q) with its full 2-part removed.
    h,c=divmod(n,1<<q)
    require(h>0,"binomial")
    mask=(1<<p)-1
    z=-(h>>val(h))
    denominator=1
    for l in range(1,min(q+1,p)):
        low=c>>(q-l)
        high=(1<<l)-1-low
        z=z*layer_product(l,low,h,p)*layer_product(l,high,-h,p)&mask
        denominator=denominator*layer_product(l,low,-1,p)&mask
    return z*pow(denominator,-1,1<<p)&mask


def witness(q,r,b,B,u,raw,p):
    J=1<<r
    A=(1<<q)+J
    g=q-J
    require(0<=b<J<=B<1<<q and val(B-b)==g,"low word")
    require(q<=u<(1<<q)+q-2*J and horner(q,r)(B,u+J-r+1)==u+J-r,"initial order")
    if q>=2*J+r-1:
        S=small_row(J,b)
        require(B==b+(S<<g) and u==2*g-r+1,"stationary case")
    top=(1<<q)+u+q
    d=top//2
    require((raw is None)==bool(top%2 or d<72),"skipped parity")
    if raw is None:
        return
    k,U,W,h=raw
    require(p<=min(q+r,d-q) and d-J>=u+p and 0<=k<1<<(u+p) and val(k-B)==u,"parameters")
    require(horner(q,r)(k,u+p+J-r)==u+p+J-r,"target match")
    mod=1<<p
    R=unit_choice(k-J,q,p)*pow(comb(A,J),-1,mod)%mod
    require(W==unit_choice(k,r,p) and R*W%mod==U,("binomial unit",q,r,b))
    # Retain the zero index of the second moment even when invisible.
    z=(R*W+W+(1<<(q+r-2*r))*pow(A>>r,-2,mod))%mod
    require(z!=0 and val(z)==h,("slope",q,r,b))


@lru_cache(maxsize=2048)
def small_row(J,b):
    return sum(comb(J,i) for i in range(b+1))


def limiting_digit(J,b,p):
    # Closed rational expression for the second correction.
    H=F()
    dx=F()
    dy=F()
    L=[F()]
    for i in range(1,J+1):
        L.append(L[-1]+F(1,i<<i))
    for i in range(b+1):
        w=(-2)**i*comb(b,i)
        u=J-i
        H+=F(w,u)
        dx-=F(w,u*u)
        dy+=F(w<<u,u)*(F(1,u)-L[u-1])
    S=small_row(J,b)
    R=sum((F(1,b-i) for i in range(J) if i!=b),F())
    z=F(J*S,2)*((2**J*dx+S*dy)/H-S*R)
    return z.numerator*pow(z.denominator,-1,1<<p)%(1<<p)


@lru_cache(1)
def cofactors(p):
    L=1<<(p-1)
    value=1
    out=[1]
    for j in range(1,L):
        h=val(j)
        f=1-(inverse_odd(j,p)<<(p-1-h))
        value=value*pow(f,-1,1<<p)%(1<<p)
        out.append(value)
    return out


def stationary(p=16):
    # At the first even case past the edge, the result can be read
    # entirely from b and J, also for every later even case.
    seen=[]
    log=sha256()
    for r in range(1,9):
        J=1<<r
        q=2*J+r+p-1
        obj=proposals.Regular(q,r,p)
        orders=[]
        for b in range(J):
            B,u,raw=obj.probe(b,p)
            witness(q,r,b,B,u,raw,p)
            k,U,W,h=raw
            z=limiting_digit(J,b,p)
            need=((small_row(J,b)<<(p-1))-1)>>J
            E=cofactors(p)[need]
            require(z==(k-B)>>u,"quadratic formula")
            require((U+W*z*E)%(1<<p)==0,"limit value")
            require((1-z*E)%(1<<p)!=0 and val(1-z*E)==h,"limit order")
            log.update(f"{q} {r} {b} {need} {z} {E} {h}\n".encode())
            orders.append(h)
        seen.append([r,q,len(orders),max(orders)])
    return seen,log.hexdigest()


def self_test():
    n=0
    for q in range(1,10):
        for k in [2**q,2**q+1,2**(q+1)-1,2**(q+2)+17,12345]:
            z=comb(k,1<<q)
            for p in [6,11,16]:
                require(unit_choice(k,q,p)==(z>>val(z))%(1<<p),"integer control")
                n+=1
    return n


def check():
    reference=json.loads(proposals.OUT.read_bytes())
    checks=self_test()
    stable,trace=stationary()
    print("Stable",stable,flush=True)
    report=proposals.run(witness)
    require(report==reference,"proposal changed")
    rows=report["rows"]
    return dict(scope="Finite tests for positive r through 8. Infinite extension uses the written stability proof.",
                binomial_controls=checks,initial_words=sum(r["tests"] for r in rows),
                tested_slopes=sum(sum(r["counts"].values()) for r in rows),
                stationary=stable,stationary_sha256=trace,
                sha256={p.name:sha256(p.read_bytes()).hexdigest() for p in
                    [HERE,Path(proposals.__file__),proposals.OUT]})


if __name__=="__main__":
    result=check()
    if sys.argv[1:]==["--record"]:
        with OUT.open("x") as f:
            f.write(json.dumps(result,indent=2)+"\n")
    else:
        require(sys.argv[1:]==[] and result==json.loads(OUT.read_bytes()),"changed receipt")
    print(result["initial_words"],result["tested_slopes"])
