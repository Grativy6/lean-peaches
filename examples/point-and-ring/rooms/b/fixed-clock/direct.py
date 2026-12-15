"""Independent controls. Compute the velocity and its radial derivative
from the original strengths. Sum Laguerre squares at high decimal precision.
Use only standard-library arithmetic.
"""
from decimal import Decimal as D, localcontext
from fractions import Fraction as Q
from math import comb, factorial


def evaluate(terms,s,r):
    q=r*r
    val=D(0)
    der=D(0)
    for c,width in terms:
        u=width+2*(3-s)
        g=c/(u*u)*(-q/u).exp()
        val+=r*g
        der+=(1-2*q/u)*g
    return val,der


def bisect(fn, a, b):
    assert fn(a)>0 and fn(b)<0
    for _ in range(105):
        mid=(a+b)/2
        if fn(mid)>0:
            a=mid
        else:
            b=mid
    return (a+b)/2


def times():
    terms=[(D(5929)/1024,D(77)/8),(-D(441)/1024,D(21)/8)]
    for s in (0,1):
        r=bisect(lambda x:evaluate(terms,s,x)[1],D(2),D(4))
        val=evaluate(terms,s,r)[0]
        print("flow",s,"radius",f"{r:.20f}","speed",f"{val:.20f}")
        assert (D("3.02333645846")<r<D("3.02333645847") if s==0
                else D("2.92587764430")<r<D("2.92587764431"))
    s=bisect(lambda t:evaluate(terms,t,D(3))[1],D(0),D(1))
    assert D(".213120351700")<s<D(".213120351701")
    print("time switch",f"{s:.20f}")


def lag(n):
    # Independently sum x exp(-x) L_j(x)^2 at x=2n using normalized
    # three-term steps. No matrix products or diagonal shortcut.
    x=D(2*n)
    prev=D(0)
    now=(-D(n)).exp()
    acc=D(0)
    for j in range(n):
        acc+=now*now
        prev,now=now,((2*j+1-x)*now-j*prev)/(j+1)
    return x*acc


def earlier():
    # Pressure time 2. The turn straddles the pressure, from time 1 to 3.
    def beta(p,k):
        return Q(factorial(p-1)*factorial(k),factorial(p+k))
    for k in (0,1,4,16,32):
        terms=[(Q(6+j)*(-1)**j*comb(k,j),Q(2+j)) for j in range(k+1)]
        P=sum(c*d/(2*(u+4)*(v+4)*(u+v+8)) for c,u in terms for d,v in terms)
        T=sum(2*c/((u+2)*(u+6)) for c,u in terms)
        assert P==beta(12,2*k)/2 and T==beta(8,k)+beta(4,k)
        print("earlier turn",k,"ratio T²/P",float(T*T/P))


def alternative():
    # Pressure excess and turn shortfall of exactly one part per million.
    eps=D("1e-6")
    x,y=D(21)/16,D(77)/16
    T=(1-eps)/16
    P=(1+eps)/256
    eta=((P-T*T)*x*y).sqrt()
    terms=[(4*y*y*(T-eta/y),2*y), (4*x*x*(-T+eta/x),2*x)]
    check_t=sum(c*(y-x)/((u+2*x)*(u+2*y)) for c,u in terms)
    check_p=sum(c*d/(2*u*v*(u+v)) for c,u in terms for d,v in terms)
    assert max(abs(check_t-T),abs(check_p-P))<D("1e-70")
    r=bisect(lambda r:evaluate(terms,1,r)[1],D(2),D(4))
    assert D(1)<r<D(3)
    print("same shifted readings P",P,"T",T,"near radius",f"{r:.15f}")


if __name__=="__main__":
    earlier()
    with localcontext() as ctx:
        ctx.prec=84
        times()
        alternative()
        for n in (4815,223120):
            v=lag(n)
            if n==223120:
                assert D("71021.352701136")<v<D("71021.352701137")
            print("Laguerre direct",n,f"{v:.28f}")
