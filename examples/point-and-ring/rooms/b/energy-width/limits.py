"""Outer brackets for the high-precision width premium. No finite ppm inference."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/"energy-limit"))
from constants import I,Q,exp,pi,evaluate,kernel

ll,lh=Q("1.208822747531497"),Q("1.208822747531498")
lam=I(ll,lh)
cl,al=evaluate(ll)
ch,ah=evaluate(lh)
assert 2*al>cl and 2*ah<ch
gamma=2*lam.sqrt()*I.raw(ch.a,cl.b)
slope=Q("1.5")*kernel(8)/(Q("2.5")**3)
curv=slope/(2*I("1.5").sqrt())
assert curv>Q(".0027")
A=lam.sqrt()/(6*pi*gamma)


def check(delta):
    rate=(1+I(delta)).sqrt()
    required=gamma/rate
    loss=gamma-required
    eps=(loss/curv).sqrt()
    low,high=lam-eps,lam+eps
    assert low>1 and high<Q("1.5")
    def left(c):
        omitted=exp(I(-12*c*c))/(24*c+1/c)
        return 2*low.sqrt()*omitted/(pi*(1+high*exp(I(-4*c*c))))>loss
    def right(c):
        omitted=exp(I(-12*c*c))/(24*c)
        return 2*lam.sqrt()*omitted/pi<loss
    def search(above):
        a,b=Q(1,3),Q(2)
        assert not above(a) and above(b)
        for _ in range(21):
            mid=(a+b)/2
            if above(mid):b=mid
            else:a=mid
        return a,b
    lower=search(lambda c:not left(c))[0]
    upper=search(right)[1]
    assert left(lower) and right(upper)
    L=lower*rate*(lam/high).sqrt()
    U=upper*rate*(lam/low).sqrt()
    print("premium",delta,"minimum band",I(lower,upper).show(6),
          "normalized width",I.raw(L.a,U.b).show(6))


if __name__=="__main__":
    print("gamma",gamma.show(15),"quadratic coefficient lower",curv.show(9))
    print("small-premium constant",A.show(12),"constant inside log",(A*I(12).sqrt()).show(12))
    for j in (3,4,6,8,10,12):check(Q(1,10**j))
