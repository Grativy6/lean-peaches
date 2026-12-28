"""Shifted coordinates x−844 and y+87. The common parameter is normalized clearance."""
from shared import *
from fractions import Fraction as F
from math import isqrt
from functools import lru_cache
X=tuple(range(1,22,2));Y=(9,11,13,15)
AXES='x'*11+'y'*4
NAMES=tuple(f'X{i}'for i in range(1,12))+tuple(f'Y{i}'for i in range(1,5))
REF=((50815377200,1461588522072,1053987403),(502437894672,598250497992,-205264479),
     (1324473818080,-620267928,-988036))
OVAL=((3836648,110346489,-89375),(37934910,45110760,-84490),(100000000,-200000,150))
def at(p,x,d=1):return p[0]*d*d+p[1]*d*x+p[2]*x*x
def level(p,d,w):return tuple(20*x-w*y for x,y in zip(p,d,strict=True))
def bracket(q,s):
    # Last integer strictly before the increasing root. Validate it directly.
    c,b,a=q
    need(c<0<sum(q),'outside')
    if a==0:j=(-c*s-1)//b
    else:
        k=isqrt((b*b-4*a*c)*s*s)
        j=(k-b*s)//(2*a)
        if at(q,j,s)>=0:j-=1
    need(at(q,j,s)<0<=at(q,j+1,s),'bracket')
    return j
def mark(q,n):
    # Return the only nearest integer after proving this event is strictly inside the bin.
    k=2*10**n
    j=(bracket(q,k)+1)//2
    need(at(q,2*j-1,k)<0<at(q,2*j+1,k),'non-unique report')
    return j
def det(t):
    (a,b,c),(d,e,f),(g,h,i)=t
    return a*(e*i-h*f)-b*(d*i-g*f)+c*(d*h-g*e)
def rising(p,d):
    a,b,c=p;u,v,w=d
    # Difference numerator divided by (s-t), bilinear on the unit square.
    k=b*u-a*v;r=c*u-a*w;z=c*v-b*w
    return min(k,k+r,k+2*r+z)>0
def shape(t):
    a,b,c=t[2]
    need(a>0 and a+b+c>0 and (c<=0 or b>=0 or b+2*c<=0 or 4*a*c>b*b),'denominator')
    need(all(rising(p,t[2])for p in t[:2]),'progress')
    delta=b*b-4*a*c
    return 'line' if det(t)==0 else 'hyperbola' if delta>0 else 'ellipse' if delta<0 else 'parabola'
def wall(t,i):return level(t[int(i>=11)],t[2],(X+Y)[i])
def make_line():
    # Interpolate y at the last two vertical display changes, then freeze rounded rational coefficients.
    m=408852354077569730488418
    b=363898654518679815477787
    return (tuple(v*10**24 for v in REF[0]),tuple(m*x+b*z for x,z in zip(REF[0],REF[2])),tuple(z*10**24 for z in REF[2]))
LINE=make_line()
@lru_cache(None)
def ticks(t,n):return tuple(mark(wall(t,i),n)for i in range(15))
def polynomial(t):
    return [[str(x)for x in seq]for seq in t]
def choose(digits):
    need(type(digits)is int and 8<=digits<=15,'control digits')
    a,b=ticks(REF,digits),ticks(LINE,digits)
    same=[i for i in range(15)if a[i]!=b[i]]
    need(same==[11,12] and shape(REF)=='hyperbola'and shape(LINE)=='line','crossings')
    return a,b
