"""Signed lattice on both sides of zero. Group by actual radius, then split into exact orbits."""
from math import isqrt,gcd
from functools import lru_cache
from measure import need

def turn(p):
    x,y=p;return -y,x+y
def orbit(p):
    a=p;rows=[]
    for _ in range(6):
        rows.append(a);a=turn(a)
    need(a==p and len(set(rows))==6,p)
    return rows
def rep(p):
    [r]=[q for q in orbit(p)if q[0]>0 and q[1]>=0];return r
def primitive(p):
    a,b=p;g=gcd(a,b);return a//g,b//g
@lru_cache(None)
def sectors(limit):
    k=isqrt(4*limit//3);points=[[]for _ in range(limit+1)]
    for a in range(-k,k+1):
        for b in range(-k,k+1):
            n=a*a+a*b+b*b
            if 1<=n<=limit:points[n].append((a,b))
    result=[[]]
    for n,f in enumerate(points[1:],1):
        cells=[p for p in f if p[0]>0 and p[1]>=0]
        need(sorted(y for p in cells for y in orbit(p))==f,n)
        result.append(cells)
    return result
