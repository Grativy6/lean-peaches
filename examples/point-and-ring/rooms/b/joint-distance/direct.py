"""Independent numerical checks of the packet integral and finite projection.
This uses the coefficient recurrence directly and never subtracts huge
alternating polynomials. It does not evaluate a final physical coefficient list.
"""
from math import erf,pi,sqrt,exp,e,fsum
from cmath import exp as cexp
from decimal import Decimal as D,localcontext


def integrate(f,a,b,n):
    d=(b-a)/(2*n)
    return d/3*(f(a)+f(b)+fsum((4 if j%2 else 2)*f(a+j*d) for j in range(1,2*n)))


def packet(r):
    def char(w):
        z=1-4j*w/r**2
        return cexp(1j*w*(1/z-1))/z**2
    def wave(w):
        return exp(-w*w/2)*char(20000+128*w).real/sqrt(2*pi)
    x=integrate(wave,-10,10,1024)
    print("packet mean at R",format(x,".12f"))
    print("raw response before subtracting center",format(sqrt(8*e)*x,".12f"))
    assert sqrt(8*e)*x>.005


def coeff(r,m,stop):
    with localcontext() as ctx:
        ctx.prec=56
        r=D(str(r))
        mu=D(m)
        a=4*mu/r**2
        tau=(1-a)/(1+a)
        x=2*mu/(1-a*a)
        # Generate the coefficients of the order-one Laguerre polynomials.
        # This recurrence uses no estimates for ordinary Laguerre polynomials.
        prev,q=D(0),(-mu/(1+a)).exp()
        prefix,tail=D(0),D(0)
        scale=(2*mu).sqrt()/(1+a)**2
        for j in range(stop):
            c=scale*(q-prev/tau)
            if j<m:
                prefix+=c*c
            else:
                tail+=c*c
            prev,q=q,((2*j+2-x)*q-(j+1)*prev)/(j+1)
            scale*=tau
        return float(prefix),float(tail)


def main():
    r=15367.4666
    packet(r)
    used,missing=coeff(r,24960,120000)
    norm=8*e*(used+missing)
    print("numerical squared norm",format(norm,".11f"))
    print("truncated tail norm",format(sqrt(8*e*missing),".12f"))
    assert abs(norm-33330.1156318744)<1e-8 and 0<sqrt(8*e*missing)<.00254
    print("m r projected cost / r, limiting cost / r")
    for c in [.125,.3125,.5,1.,1.25]:
        limit=e*sqrt(2/pi)*erf(sqrt(8)*c)
        for m in [64,512,4096]:
            r=m/c
            v=8*e*coeff(r,m,m)[0]/r
            print(m,format(r,".3f"),format(v,".9f"),format(limit,".9f"))
        assert abs(v-limit)<.001


if __name__=="__main__":
    main()
