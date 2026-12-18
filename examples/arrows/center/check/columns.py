"""Coordinates of the ten antipodal lines and their orthogonal symmetries."""
from itertools import product
def rotate(v,i):
    return v[-i:]+v[:-i]
def neg(v):
    return tuple(-x for x in v)
def dot(a,b):
    x,y,z,u,v,w=a
    p,q,r,g,h,l=b
    t=u*g+v*h+w*l
    return (x*p+y*q+z*r+t,x*g+y*h+z*l+u*p+v*q+w*r+t)
def diff(a,b):
    return tuple(x-y for x,y in zip(a,b))
S=(1,-1)
cube=[s+(0,0,0) for s in product(S,repeat=3)]
rect=[rotate((0,-a,0),j)+rotate((0,a,b),j) for j in range(3) for a,b in product(S,repeat=2)]
half=[p for p in cube+rect if next(x for x in p if x)>0]
D=half+[neg(p) for p in half]
def symmetries():
    G=[[dot(a,b) for a in D] for b in D]
    def visit(P):
        j=len(P)
        if j==20:
            yield P
            return
        for x in range(20):
            if x in P:continue
            if all(G[j][k]==G[x][v] for k,v in enumerate(P)):
                yield from visit(P+(x,))
    return list(visit(()))
