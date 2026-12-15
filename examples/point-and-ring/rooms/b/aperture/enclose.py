"""Rational enclosures for one finite-aperture design. Run with python3 -B.
Only the rational interval helper is imported. The reductions are proved
in moments.md and radius.md. All decimal inputs below denote rationals.
"""
from fractions import Fraction as Q
from math import factorial, isqrt
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/"opposite"))
from price import I, box, check, show

D = 34
reg = I("2.93620","2.93680")
center = I("2.93666449174")
aL, aU = I("0.00012430626"), I("0.00012430629")
cL, cU = I("2.9366644915"), I("2.9366644920")
energy_c = I("2.936491859830819","2.936491859830822")


def root(x):
    check(x.lo>=0,"sqrt")
    k=10**D
    return I(Q(isqrt(int(x.lo*k*k)),k), Q(1+isqrt(int(x.hi*k*k)),k))


def exponential(x):
    x=box(x).round_out(D)
    check(x.size()<=2,"exp domain")
    # Taylor through 48. First omitted absolute term times two
    # dominates the entire remainder since each next ratio <= 2/50.
    s=I(1)
    for i in range(48,0,-1):
        s=(1+x*s/i).round_out(D)
    e=2*Q(2**49,factorial(49))
    return (s+I(-e,e)).round_out(D)


def P(x,k=0):
    # k-th derivative of sum x^n/(n!(n+1)!).
    check(0<=x.lo<=x.hi<=1,"P domain")
    x=x.round_out(D)
    t=I(Q(1,factorial(k+1)))
    s=t
    for n in range(1,20):
        t=(t*x/(n*(n+k+1))).round_out(D)
        s+=t
    return s+I(0,Q(2,factorial(20)*factorial(21+k)))


def data(c):
    p=((3-c)/(1+c)).round_out(D)
    z=(1/(16*(c-1))).round_out(D)
    k=((1+p)**2/32).round_out(D)
    N=(P(z**2)*exponential(-2*p*z)/(1-p**2)**2).round_out(D)
    Dlog=(p+(1-p**2)/64-z+z**2*P(z**2,1)/P(z**2)).round_out(D)
    return p,z,k,N,Dlog


def loss(c):
    N=data(c)[3]
    return 4*(1-1/N)


def C_and_S(c,r):
    p,_,k,_,_=data(c)
    w=(r**2/8).round_out(D)
    A=1-2*(1+p)*w
    b=k*w
    C=exponential(-p*w)*(A*P(b)+2*b*P(b,1))
    S=(1-4*w+8*w*w)*P(w*w)-8*w**3*P(w*w,1)
    return C.round_out(D),S.round_out(D)


def branch(c,r,sign):
    N=data(c)[3]
    C,S=C_and_S(c,r)
    return C+sign*root((N-1)*S)


def intervals(c,lower,upper):
    # At each side enclose the unique zero of the extremal derivative.
    for sign,(a,b) in zip((-1,1),(lower,upper)):
        check(branch(c,I(a),sign).lo>0 and branch(c,I(b),sign).hi<0,
              ("radius endpoint",sign,a,b))
    print("time",show(c,15),"peak extrema",*lower,*upper)


def clock_min():
    check(data(I(energy_c.lo))[4].lo>0>data(I(energy_c.hi))[4].hi,"clock root")
    e=loss(energy_c)
    check(Q("0.00000009035")<e.lo<e.hi<Q("0.00000009037"),"clock loss")
    print("energy minimum time",show(energy_c,15),"relative energy",show(e,15))
    print("time 3 relative energy",show(loss(I(3)),15))
    print("trial radius time relative energy",show(loss(center),15))
    check(loss(I(3)).hi<Q("0.045")**2,"at three")
    # On reg the only critical point is a minimum.
    for x in (reg.lo,reg.hi):
        check(loss(I(x)).hi<Q("0.045")**2,"regular regime")
    check(exponential(-1).hi<Q("0.37"),"right edge")
    check(root(I("0.2")).hi*exponential(Q(-1,5)).hi<Q("0.37"),"left edge")
    check(root(I("0.5")).lo*exponential(Q(-1,2)).lo>Q("0.42"),"peak")
    check(exponential(1).hi<3,"derivative")
    return data(energy_c)[3].lo


def derivative(c,r,min_N):
    # d/dc of C +/- sqrt((N-1)S), using N'/N=-2 Dlog/(c-1).
    p,_,k,N,Dlog=data(c)
    w=(r**2/8).round_out(D)
    _,S=C_and_S(c,r)
    dp=-4/(1+c)**2
    dk=(1+p)*dp/16
    A=1-2*(1+p)*w
    y=k*w
    B=A*P(y)+2*y*P(y,1)
    Cp=exponential(-p*w)*(-dp*w*B-2*dp*w*P(y)+
                         dk*w*((A+2)*P(y,1)+2*y*P(y,2)))
    Np=-2*N*Dlog/(c-1)
    # Use the global minimum instead of subtracting two nearby interval bounds.
    return Cp.lo-root(S).hi*Np.size()/(2*root(I(min_N-1)).lo)


def minimax(min_N):
    # Outside reg, a pure two-coordinate limit obstructs the entire small band.
    def axis(c):
        p=(3-c)/(1+c)
        return (1+p)**2/32-2*p
    check(axis(reg.lo)<-Q(".00014") and axis(reg.hi)>Q(".00014"),"outer clocks")
    for x in (Q(".00014"),Q("5.5")):
        check(x/(1+x*x/2)>Q(".000139"),"two-dimensional witness")
    w=I(2-aU.hi,2+aU.hi)**2/8
    check((1-2*w).size()<Q(".000125") and ((3-2*w)*w).lo>Q(".999"),"outer slopes")
    # Both envelope signs increase with c throughout the relevant endpoint bands.
    low=Q(1)
    for j in range(6):
        c=I(reg.lo+j*Q("0.0001"),reg.lo+(j+1)*Q("0.0001"))
        for sign in (-1,1):
            r=2+sign*I(aL.lo,aU.hi)
            low=min(low,derivative(c,r,min_N))
    check(low>0,"clock monotonicity")
    print("both endpoint signs, derivative lower bound", show(I(low),6))
    # At aL, every c fails at least one side. At aU a feasible c exists.
    check(branch(center,2-aL,-1).hi<0<branch(center,2+aL,1).lo,"lower obstruction")
    check(branch(center,2-aU,-1).lo>0>branch(center,2+aU,1).hi,"upper witness")
    # Left and right time exclusions even at the larger tolerance.
    check(branch(cL,2-aU,-1).hi<0<branch(cU,2+aU,1).lo,"optimal clock bracket")
    print("best possible maximum radius error lies in",show(I(aL.lo,aU.hi),11))
    print("optimal time lies in",show(I(cL.lo,cU.hi),10))


if __name__=="__main__":
    minimum=clock_min()
    intervals(I(3),("1.99877478","1.99877480"),("2.03302860","2.03302861"))
    intervals(energy_c,("1.99984167","1.99984168"),("2.00007202","2.00007203"))
    intervals(center,("1.9998756937","1.9998756938"),("2.0001243062","2.0001243063"))
    minimax(minimum)
