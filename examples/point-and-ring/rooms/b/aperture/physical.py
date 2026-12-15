"""Independent finite-mixture control in the physical Gaussian widths.

The closed moment formulas and radius-root code in enclose.py are not used.
This solves finite linear systems at high precision. Printed values are
numerical checks of a proof, not exact representations of the swirls.
"""
from decimal import Decimal as D, getcontext
from fractions import Fraction as Q

getcontext().prec=118
initial=[Q(2)+Q(i,6) for i in range(-5,6)]
n=len(initial)


def check(b,why):
    if not b:
        raise ArithmeticError(why)


def decimal(x):
    return D(x.numerator)/x.denominator


def dot(x,y):
    return sum(a*b for a,b in zip(x,y))


def matvec(a,b):
    return [dot(row,b) for row in a]


def inverse(M):
    a=[row[:]+[Q(i==j) for j in range(n)] for i,row in enumerate(M)]
    for j in range(n):
        p=a[j][j]
        check(p>0,"Gram matrix pivot")
        a[j]=[v/p for v in a[j]]
        for i in range(n):
            if i!=j:
                q=a[i][j]
                a[i]=[u-q*v for u,v in zip(a[i],a[j])]
    return [row[n:] for row in a]


# Pair energies at time 1 divided by the reference value pi/128.
gram=[[64/(a+b+4)**2 for b in initial] for a in initial]
exact_inv=inverse(gram)
for j in range(n):
    check(matvec(gram,[row[j] for row in exact_inv])==[Q(i==j) for i in range(n)],"inverse")
inv=[list(map(decimal,r)) for r in exact_inv]
widths=list(map(decimal,initial))


def omega(w,q):
    return (-q/w).exp()/w**2


def velocities(coeff,r,t):
    return r*sum(c*omega(a+2*t,r*r) for c,a in zip(coeff,widths))


def gradient_row(r):
    return [(1-2*r*r/(a+6))*omega(a+6,r*r) for a in widths]


def energy(coeff):
    return 64*sum(u*v/(a+b+4)**2 for u,a in zip(coeff,widths) for v,b in zip(coeff,widths))


def construct(t,sign):
    q=D("0.25")
    obs=[omega(a+2*t,q) for a in widths]
    y=obs[n//2]
    normal=matvec(inv,obs)
    norm=dot(normal,obs)
    center=[x*y/norm for x in normal]
    radius=(1-y*y/norm).sqrt()

    def extreme(r):
        d=gradient_row(r)
        cross=dot(d,normal)
        tangent=[a-b*cross/norm for a,b in zip(matvec(inv,d),normal)]
        scale=sign*radius/dot(tangent,d).sqrt()
        coeff=[a+scale*b for a,b in zip(center,tangent)]
        return dot(d,coeff),coeff

    low,high=D("1.9"),D("2.1")
    check(extreme(low)[0]>0>extreme(high)[0],"bracket")
    for _ in range(95):
        r=(low+high)/2
        deriv,F=extreme(r)
        if deriv>0:
            low=r
        else:
            high=r
    sensor=(velocities(F,D(".5"),t)-velocities(F,D("-.5"),t))
    residual=max(abs(sensor-y),abs(energy(F)-1))
    check(residual<D("1e-60"),"readings")
    check(abs(deriv)<D("1e-25"),"derivative")
    original=[D(i==n//2) for i in range(n)]
    gap=energy([c-b for c,b in zip(F,original)])
    check(gap<D(".045")**2,"unique peak range")
    check(velocities(F,r,3)>velocities(F,D(2),3),"peak at a different radius")
    check(dot(gradient_row(r-D("1e-12")),F)>0>dot(gradient_row(r+D("1e-12")),F),"local sign")
    return r,residual,gap


if __name__=="__main__":
    print(n,"widths",*[str(w) for w in initial])
    for t in ("3","2.9364918598308205","2.93666449174"):
        for sign in [-1,1]:
            r,miss,gap=construct(D(t),sign)
            print("clock",t,"side",sign,"radius",f"{r:.14f}",
                  "reading residual",f"{miss:.1E}","discrepancy energy",f"{gap:.9E}")
