"""Two independent checks without the enclosing arithmetic.

1. Recover endpoint values for five arbitrary poles both by partial
   fractions and by integrating the three sides of a contour.
2. Evaluate two large ordinary Laguerre polynomials by explicit binomial
   coefficients and use the diagonal identity instead of summing squares.
"""
from decimal import Decimal as D, localcontext
from cmath import exp
from math import sqrt,pi,prod,fsum,factorial


def simpson(f,a,b,n):
    h=(b-a)/(2*n)
    return (h/3)*(f(a)+f(b)+fsum((4 if i%2 else 2)*f(a+i*h)
                                  for i in range(1,2*n)))


def compare():
    poles=[.25,1.5,2.7,5.,7.]
    B=9.
    worst=0
    for i,a in enumerate(poles):
        def f(z):
            return sqrt(2*a)*prod((z-b)/(z+b) for b in poles[:i])/(z+a)
        def residue(p):
            return sqrt(2*a)*prod(-p-b for b in poles[:i])/prod(
                b-p for b in poles[:i+1] if b!=p)
        value=fsum(residue(p)*exp(-p).real for p in poles[:i+1])
        core=simpson(lambda t:(exp(1j*t)*f(1j*t)).real,0,B,4096)/pi
        rays=-simpson(lambda t:(exp(1j*B-t)*f(1j*B-t)).imag,0,40,4096)/pi
        worst=max(worst,abs(value-core-rays))
        print("component",i+1,"value/core/rays",*(f"{x:.10f}" for x in (value,core,rays)))
    print("largest absolute discrepancy",format(worst,".4g"))
    assert worst<1e-10


def polynomial(n,x):
    # n! times the alternating binomial formula for L_n(x).
    term=factorial(n)
    total=term
    for j in range(1,n+1):
        term,rem=divmod(-term*x*(n-j+1),j*j)
        assert rem==0
        total+=term
    return total


def diagonal():
    n,x=4815,9632
    with localcontext() as ctx:
        ctx.prec=65
        a=D(polynomial(n,x))/D(factorial(n))
        b=D(polynomial(n-1,x))/D(factorial(n-1))
        result=n*(n*(a-b)**2+x*a*b)*D(-x).exp()
        print("alternating formula and adjacent polynomials",f"{result:.16f}")
        assert D("1532.820058676089")<result<D("1532.820058676090")


if __name__=="__main__":
    compare()
    diagonal()
