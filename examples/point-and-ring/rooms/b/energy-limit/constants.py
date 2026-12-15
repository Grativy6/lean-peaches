"""Outward checks on the one-dimensional optimization.
c(l) = integral (1+l z)^(-1) dmu, a(l) uses power -2.
All inputs to the integral are finite rational moment coefficients.
"""
from math import comb, isqrt
from functools import lru_cache
from finite import I, Q, kernel, j, B, pi, exp


@lru_cache(None)
def centered_moment(k):
    # Cancel exactly at a finer grid before rounding the whole moment.
    scale=10**96
    left=right=0
    for i in range(k+1):
        root=isqrt(3*scale**2//(3+i))
        coef=(-2)**i*comb(k,i)
        left+=min(coef*root,coef*(root+1))
        right+=max(coef*root,coef*(root+1))
    return kernel(6)*I(Q(left,scale),Q(right,scale))


def evaluate(l,n=100):
    # 1/(1+l*z) = (1+l/2)^(-1) sum rho^j (1-2z)^j.
    d=1+l/2
    r=l/(2+l)
    assert 0<r<1
    c,a=I(0),I(0)
    for k in range(n+1):
        v=centered_moment(k)*r**k
        c+=v
        a+=v*(k+1)
    c/=d
    a/=d*d
    ce=Q(1,10)*r**(n+1)/(1-r)/d
    ae=Q(1,10)*r**(n+1)*(n+2)/(1-r)**2/d**2
    return c+I(-ce,ce),a+I(-ae,ae)


def max_speed():
    r=I("2.9258776443025","2.9258776443027")
    # Opposite derivative signs rechecked before using this sharp bracket.
    def prime(r):
        return sum(a*(k/(k+2))**2*(1-r*r/(k+2))*exp(-r*r/(2*(k+2))) for k,a in j.ref.items())
    assert prime(I("2.9258776443025"))>0 and prime(I("2.9258776443027"))<0
    m=j.speed(j.ref,r)
    v=r**4/64
    J=r*r/64*exp(-(r*r)/4)*((4+r*r/2)*j.P(v)+4*v*j.P(v,1))
    return m,J-128*m*m


def constants(emit=True):
    left,right=Q("1.208822747531497"),Q("1.208822747531498")
    cl,al=evaluate(left)
    cr,ar=evaluate(right)
    assert 2*al-cl>0 and 2*ar-cr<0
    # c is decreasing, so the two endpoint enclosures trap the unknown c.
    h=I(left,right).sqrt()
    c=I.raw(cr.a,cl.b)
    gamma=2*h*c
    m,G=max_speed()
    L=pi/2*m**4/gamma**2
    R=m*m/(h*gamma)
    nearest=m*m/kernel(4)
    eb=pi/2*j.ip(j.start(j.ref),j.start(j.ref))
    offset=eb-2*pi*m*m*G/gamma**2
    if emit:
        print("2a-c at endpoints", (2*al-cl).show(20),(2*ar-cr).show(20))
        print("root",I(left,right).show(15),"gamma",gamma.show(15))
        print("nominal maximum",m.show(14),"unused direction",G.show(12))
        print("pressure scale times initial energy",L.show(14))
        print("pressure scale times least-energy radius",R.show(13))
        print("pressure scale times nearest radius",nearest.show(13))
        print("radius ratio",(R/nearest).show(10))
        print("nominal energy",eb.show(11),"offset",offset.show(11))
        print("equal errors e times energy",(L*128/3).show(11))
        print("equal errors e times least-energy radius",(R*128/3).show(10))
        print("equal errors constant term",(offset-L*128/3*Q(11,3)).show(10))
        print("at one ppm the two-term expression gives",(L*(1-j.EPS)**4/B+offset).show(7))
    return L,R,nearest,offset


def compromise():
    L,R,nearest,_=constants(False)
    m,_=max_speed()
    D=pi/2*m**4/L
    premium=kernel(2)*D/kernel(4)**3
    lo,hi=Q("3.618975731"),Q("3.618975733")
    c0,a0=evaluate(lo)
    c1,a1=evaluate(hi)
    assert D*a0<kernel(4)*c0**2 and D*a1>kernel(4)*c1**2
    c=I.raw(c1.a,c0.b)
    a=I.raw(a1.a,a0.b)
    b=(c-a)/I(lo,hi)
    fraction=kernel(4)*b/c**2
    print("nearest energy factor",premium.show(10))
    print("balanced parameter",I(lo,hi).show(10),"common factor",fraction.show(10))
    assert Q("1.01083547")<fraction<Q("1.01083549") and fraction<R/nearest


if __name__=="__main__":
    constants()
    compromise()
