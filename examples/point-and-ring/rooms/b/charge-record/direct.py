"""Numerical cross-check by angular quadrature and direct spatial integration.
No interval functions or analytic radial-kernel evaluator are imported.
The power rows in the last table are instantaneous, before any braking.
"""
from math import sqrt, sin, cos, exp, log, expm1, pi, comb, fsum
from fractions import Fraction


def simpson(f,a,b,n):
    h=(b-a)/(2*n)
    return h/3*(f(a)+f(b)+fsum((2 if i%2==0 else 4)*f(a+i*h)
                               for i in range(1,2*n)))


def reference(t,q):
    return exp(-q/(2+2*t))/(2+2*t)**2


def direct():
    I=pi*simpson(lambda t:simpson(lambda q:q*reference(t,q)**2,
                                 1.95**2,2.05**2,10),1.75,1.76,10)
    print("direct benchmark",format(I,".15f"))
    assert 1.2759805273e-5<I<1.2759805274e-5


# Average the 4-D heat density over the sphere using sine-squared weights.
nodes=[(cos(i*pi/83),2/83*sin(i*pi/83)**2) for i in range(1,83)]


def kernel(d,q,y):
    return fsum(m*exp(-(q+y-2*sqrt(q*y)*z)/(2*d)) for z,m in nodes)/(4*d*d)


def compare():
    # The contact is at the outside edge of the load, the candidate at r=3.
    t,q=1.76,2.05**2
    p=(3-t)/(1+t)
    z=q/(4*(t-1))
    k=2*q/(1+t)**2
    b,w=.5,9/8
    def angular(x):
        return fsum(m*exp(2*sqrt(x)*u) for u,m in nodes)
    def U(s):
        return sqrt(s)*exp(-(1+p)*s)*angular(k*s)
    def K(a,d):
        return sqrt(a*d)*exp(-a-d)*angular(a*d)
    N=exp(-2*p*z)*angular(z*z)/(1-p*p)**2
    expect=[N,U(b),U(w),K(b,b),K(b,w),K(w,w),1,1]
    # Logically independent of the series cover. Simpson in radial distance.
    def row(r):
        y=r*r
        L=kernel(t-1,q,y)/(8*reference(t,q))
        B=8*sqrt(b)*kernel(2,8*b,y)
        V=8*sqrt(w)*kernel(2,8*w,y)
        X=8*reference(1,y)
        return [2*r**3*a for a in (L*L,L*B,L*V,B*B,B*V,V*V,L*X,X*X,
                L**2*y,B**2*y,V**2*y,(L-2*(B-V))**2*sqrt(1+y/200**2))]
    h=1/256
    rows=[row(i*h) for i in range(20*256+1)]
    v=[h/3*(x[0]+x[-1]+2*fsum(x[2:-1:2])+4*fsum(x[1::2])) for x in zip(*rows)]
    delta=max(abs(a-b) for a,b in zip(v,expect))
    print("max error on 8 products",format(delta,".3g"))
    assert delta<2e-9
    means=[v[j]/v[i] for j,i in zip((8,9,10),(0,3,5))]
    assert all(x<=y for x,y in zip(means,(q+2*(t-1),8*b+4,8*w+4)))
    print("square-kernel mean radii squared",*(round(a,7) for a in means))
    print("weighted gap norm, one boundary point",format(sqrt(v[-1]),".10f"))
    assert sqrt(v[-1])<.938


def shell():
    # Direct expansion at a rational x, before any approximations.
    for n in range(1,20):
        x=Fraction(3,5)
        assert sum((-1)**j*comb(n,j)*4**n*x**(n+j)
                   for j in range(n+1))==(4*x*(1-x))**n
    print("M, terms, power for (1+r^2)^(-1/2), power for (1+r^2)^(-1)")
    for M in (200,400,800,1600,3200,6400,12800):
        n=(M//100)**2
        def f(r,a):
            z=expm1(log(2)*(1-(r/M)**2))
            return 2*pi*r**3/M**2*(1-z*z)**(2*n)/(1+r*r)**(a/2)
        def power(a):
            return simpson(lambda r:f(r,a),max(0,M-900),M+900,3000)
        v,w=power(1),power(2)
        print(M,n+1,round(v,6),round(w,9))
    limit=2*pi*sqrt(pi)*100/(sqrt(8)*log(2))
    assert abs(v/limit-1)<.001 and abs(M*w/limit-1)<.001


if __name__=="__main__":
    direct()
    compare()
    shell()
