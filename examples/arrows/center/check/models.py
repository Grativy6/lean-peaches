"""Exact arithmetic for a+b*phi."""
from fractions import Fraction as Q
from columns import diff,neg
O=(0,0)
I=(1,0)
V=(0,)*6

def add(a,b):
    return tuple(x+y for x,y in zip(a,b,strict=True))
def k(n,a):
    return tuple(n*x for x in a)
def mul(a,b):
    return (a[0]*b[0]+a[1]*b[1],a[0]*b[1]+a[1]*b[0]+a[1]*b[1])
def div(a,b):
    den=b[0]*b[0]+b[0]*b[1]-b[1]*b[1]
    c=mul(a,(b[0]+b[1],-b[1]))
    return (Q(c[0],den), Q(c[1],den))
