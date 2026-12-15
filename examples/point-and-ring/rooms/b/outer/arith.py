"""Small outward-rounded interval library. All bounds use integers or fractions."""
from fractions import Fraction as Q
from math import factorial, isqrt
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"frame"))
from tilt import PI as MACHIN

K=10**28


def require(ok, label):
    if not ok:
        raise ArithmeticError(label)


def num(x):
    return x if isinstance(x,I) else I(x)


class I:
    __slots__=("a","b")

    def __init__(self,l,r=None):
        x,y=Q(l),Q(l if r is None else r)
        require(x<=y,"order")
        self.a=(x*K)//1
        self.b=-((-y*K)//1)

    @classmethod
    def raw(cls,a,b):
        w=object.__new__(cls)
        w.a,w.b=a,b
        return w

    def __neg__(self):
        return I.raw(-self.b,-self.a)

    def __add__(self,t):
        if isinstance(t,int):
            return I.raw(self.a+t*K,self.b+t*K)
        u=num(t)
        return I.raw(self.a+u.a,self.b+u.b)

    __radd__=__add__

    def __sub__(self,t):
        return self+(-t)

    def __rsub__(self,t):
        return -self+t

    def __mul__(self,t):
        if isinstance(t,int):
            return I.raw(self.a*t,self.b*t) if t>=0 else I.raw(self.b*t,self.a*t)
        u=num(t)
        if 0<=self.a and 0<=u.a:
            return I.raw(self.a*u.a//K,-((-self.b*u.b)//K))
        a,b,c,d=self.a*u.a,self.a*u.b,self.b*u.a,self.b*u.b
        return I.raw(min(a,b,c,d)//K,-((-max(a,b,c,d))//K))

    __rmul__=__mul__

    def __truediv__(self,t):
        if isinstance(t,int) and t>0:
            return I.raw(self.a//t,-((-self.b)//t))
        u=num(t)
        require(u.a>0,"denominator")
        return self*I.raw(K*K//u.b,-((-K*K)//u.a))

    def __rtruediv__(self,t):
        return num(t)/self

    def __pow__(self,j):
        require(isinstance(j,int) and j>=0,"power")
        if not j:
            return I(1)
        a,b=self.a**j,self.b**j
        d=K**(j-1)
        low=0 if j%2==0 and self.a<=0<=self.b else min(a,b)
        return I.raw(low//d,-((-max(a,b))//d))

    def sqrt(self):
        require(self.a>=0,"square root")
        return I.raw(isqrt(self.a*K), isqrt(self.b*K)+1)

    def __lt__(self,t):
        return self.b<num(t).a

    def __gt__(self,t):
        return self.a>num(t).b

    def show(self,n=10):
        def fmt(k):
            return ("-" if k<0 else "")+f"{abs(k)//10**n}.{abs(k)%10**n:0{n}d}"
        return "["+fmt(self.a*10**n//K)+", "+fmt(-((-self.b*10**n)//K))+"]"


pi=I(*MACHIN)


def exp(x):
    # Horner at |x/64| <= 1. Absolute tail <= 2/31!, then six squarings.
    t=num(x)/64
    require(max(-t.a,t.b)<=K,"exp range")
    y=I.raw(K,K)
    for i in range(30,0,-1):
        y=1+t*y/i
    y+=I.raw(-1,1)
    return y**64


def P(x,j=0):
    # Derivative order j of sum x^i/(i! (i+1)!). Keep the first 81 terms.
    # For x<=256, omitted sum <= 2*256^81/(81!82!) < 10^-28.
    x=num(x)
    require(x.a>=0 and x.b<=256*K,"series range")
    t=I(Q(1,factorial(1+j)))
    y=t
    for n in range(1,81):
        t=t*x/(n*(n+1+j))
        y+=t
        # The next ratio and every later one is at most 1/2.
        if t.b<=2 and 2*x.b<=K*(n+1)*(n+2+j):
            return I.raw(y.a,y.b+t.b)
    return I.raw(y.a,y.b+1)


require(2*256**81*K<factorial(81)*factorial(82),"tail")
require(2*K<factorial(31),"exp tail")


def qcharge(y):
    """Charge at y = 2/(1+t)."""
    return pi/256*((6+12*y+12*y*y+8*y**3)*exp(-2*y)-142*exp(-4))
