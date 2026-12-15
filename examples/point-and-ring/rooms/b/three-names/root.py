"""Rational enclosures of the repeating block and endpoint losses."""
from fractions import Fraction as F
from math import comb
from pathlib import Path
import sys
from finite import LO,HI,DEN,end_row
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/"outer"))
from arith import I

MIN=F(LO,DEN)
MAX=F(HI,DEN)


def spectral(x):
    r=(x-2-(x*(x-4)).sqrt())/2
    s=(-x-2+(x*(x+4)).sqrt())/2
    assert 0 < -s < r < 1
    u=[(r**(j+1)-s**(j+1))/(r-s) for j in range(7)]
    f=x*x-10-8*u[1]-2*u[2]
    n=2*(r*r/(1-r*r)+s*s/(1-s*s)-2*r*s/(1-r*s))/(r-s)**2-1
    return f,n,u


def bracket():
    left=spectral(I(MIN))[0]
    right=spectral(I(MAX))[0]
    assert left<0<right
    print("boundary",left.show(12),right.show(12))
    rho=I(MIN,MAX)
    _,n,u=spectral(rho)
    print("norm squared",n.show(8))
    for j,lo in [(1,".113828"),(2,".116093")]:
        x=end_row(j)
        a=(x[0]+2*sum(t*v for t,v in zip(x[1:],u[1:])))**2/(n*rho**(2*j+1))
        print("end",j,"squared projection",a.show(9))
        assert a>F(lo)
    assert u[0].a<=10**28<=u[0].b
    # Energy missing from the length-one tokens on the top direction.
    loss_up=1-4/rho+2*(1-u[1])**2/(n*rho)
    L=[u[j]+2*u[j-1]+(u[j-2] if j>=2 else 0) for j in range(1,6)]
    loss_down=1-4/rho+2*sum((a-b)**2 for a,b in zip(L,L[1:]))/(n*rho**3)
    print("loss lower-bound enclosures",loss_up.show(8),loss_down.show(8))
    assert loss_up>F(".014") and loss_down>F(".014")


def triple():
    # Infinite positive test vector with a constant tail for U^3 D^3.
    coeff=[comb(6,i) for i in range(7)]
    def row(v,i):
        return sum(a*v[min(len(v)-1,i+j-3)] for j,a in enumerate(coeff) if i+j>=3)
    v=[100000]
    for step in range(1,110):
        v=[v[0]]+[(row(v,i)+64)//65 for i in range(1,3*step+1)]
    assert min(v)>0
    assert 2*row(v,0)-v[0] <= 65*v[0]
    # After len(v)+2 the full input band lies in the constant tail.
    for i in range(1,len(v)+3):
        assert row(v,i)<=65*v[min(i,len(v)-1)]
    assert sum(coeff)==64
    print("U^3 bound 65, first row",2*row(v,0)-v[0],"vs",65*v[0],
          "constant tail",v[-1],"from",len(v)-1)


def comparisons():
    a,b=F(".113828"),F(".116093")
    A,B=F(".113837"),F(".116102")
    eps=F(".003")
    floor=F(".11494")
    assert A-a==B-b==eps**2
    assert a*b>(floor+eps**2)**2
    assert b>floor>A
    assert B*F(".1135")<floor**2
    assert 65<4*MIN**2
    # Any three-letter token requires at least one other odd-length token.
    assert B**2*(65/MIN**3)*(4/MIN)<floor**2
    # First length-one deviation. The seminorm loss persists after error eps.
    assert a*F(".014")>F(".0399")**2
    assert B*(B-(F(".0399")-eps)**2)*(4/MIN)<floor**2
    print("rational comparison floor",floor,"all strict inequalities passed")


if __name__=="__main__":
    bracket()
    triple()
    comparisons()
