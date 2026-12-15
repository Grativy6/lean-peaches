"""Outward check of the common Laguerre truncation at one ppm."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/"energy-cost"))
from joint import I,Q,exp,pi,power,B,UPPER,TINY,pair
from outside import R,ALPHA,BETA,FEE,CAP,base,check_center

N=2_000_000-34
a=Q(N)/R**2


def remainder(t):
    s=32 if t==3 else 44
    h=2*a*t
    A,C=1+h,1-h
    radius=1+s/R
    D=A+C*radius
    assert 0<C<1 and 1<radius<A/C
    loss=a*R**2*(A-C*radius)/(A*C*D)
    assert loss>=1
    exponent=a*R**2*(radius-1)/D-N*(s/R-(s/R)**2/2)
    assert -64<exponent<0
    bound=2*a*R*exp(I(exponent))/(D**2*I((N+1)*(1-radius**(-2))).sqrt())
    print("time",t,"circle loss",I(loss).show(4),"log factor",I(exponent).show(4),
          "tail times 1e22",(bound*10**22).show(7))
    return bound


def check():
    center,residual=base()
    check_center(center,residual)
    assert len(center)==34
    q=power(Q("1.20882"),10)
    err=sum(abs(z)*remainder(3+2*i)for i,z in enumerate(q))
    print("all tails after amplitude, times 1e15",(BETA*err*10**15).show(6))
    # The remaining 1e-15 is reserved for the fixed-degree conversion.
    delta=Q("1e-14")
    assert BETA*err+Q("1e-15")<delta

    # Replay the shared four strict tests, now charging the error explicitly.
    _,a0=pair(q,3,q,3,0,R,True)
    p0,p1=pair(q,4,q,4,-1,R,True)
    v0,_=pair(q,3,[Q(1)],3,0,R,True)
    assert BETA**2*p1/R**3+residual+TINY<Q(".00016")**2
    heat=Q("1.04")*delta
    assert heat**2>Q(17,16)*delta**2 and heat**2<2*delta**2
    toll=2*Q(".00016")*heat+heat**2
    lo=I(B-residual)-ALPHA**2*p1/R**3-TINY-toll
    hi=BETA**2*p0/R**3-(B-residual)-TINY-toll
    assert lo>0 and hi>0
    print("twice-pressure clearances times 1e18",(lo*10**18).show(5),(hi*10**18).show(5))

    projected=10*delta
    assert pi*8**2/2>256*Q(".30")
    speed=ALPHA*v0/R-CAP-TINY-2*projected
    assert speed>Q("5e-12")
    raw=FEE+pi*BETA**2*a0/(2*R)+TINY
    assert raw<pi*124**2/2
    cost=raw+pi*(2*124*projected+projected**2)/2
    assert cost<UPPER
    print("speed clearance",speed.show(15),"energy",cost.show(11))
    print("total width ceiling",N+len(center))


if __name__=="__main__":
    check()
