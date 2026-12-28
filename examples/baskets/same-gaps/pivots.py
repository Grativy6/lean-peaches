"""Reference for all 1,001 points on the curve and every contact mask, using two pivots."""
from four import need,P
from sweep import changed
from math import gcd
from functools import lru_cache
anchors=(11,22,56,61)
def samples():
    yield P
    yield changed(0,(0,110))
    yield changed(57,(623,-36))
    yield changed(54,(363,-626))
    copy=P.copy()
    other=[i for i in range(62)if i not in anchors]
    for i,j in zip(other,reversed(other)):copy[i]=P[j]
    yield copy
    for i,(x,y)in enumerate(P):
        if i not in anchors:yield changed(i,(x,y+1))
D=1396000
@lru_cache(None)
def parameters(j):
    w=D-497*j
    # Line equations G*2x+V*2y=A, H*2x-Z*2y=B. Center coordinates never change.
    G,V,H,Z=148*D+w,641*D-w,438*D+w,396*D-w
    A=308*V-379*G; B=874*H+1078*Z
    return G,V,H,Z,A,B,w
def apex(j):
    g,v,h,z,a,b,_=parameters(j)
    X,Y,R=a*z+v*b,a*h-g*b,2*(g*z+v*h)
    need(700*R<X<900*R and (2*g*X+2*v*Y==a*R)and(2*h*X-2*z*Y==b*R),'pivot solve')
    f=gcd(X,Y,R)
    return j,X//f,Y//f,R//f
def angle(j):
    w=D-497*j
    p=339366*D*D+451*w*D-2*w*w
    q=189012*D*D-1623*w*D
    f=gcd(p,q)
    return p//f,q//f
@lru_cache(maxsize=192)
def column(x,y):
    out=[]
    for j in range(1001):
        g,v,h,z,a,b,w=parameters(j)
        first=abs(2*(g*x+v*y)-a)-789*w
        second=abs(2*(h*x-z*y)-b)-834*w
        out.append(int(first<=0)+2*int(second<=0)+4*int(first==0 or second==0))
    return bytes(out)
@lru_cache(None)
def fixed():
    return [apex(j)for j in range(1001)]
def calculate(b,p):
    need(all(p[i]==P[i]for i in anchors)and len(set(p))==62,'changed anchor')
    if b==75:return fixed()
    states=[[0,0,0]for _ in range(1001)]
    for i,(x,y)in enumerate(p):
        for j,value in enumerate(column(x,y)):
            if not value:continue
            need(x<700,'truncated')
            masks=states[j]
            for k in range(3):
                if value>>k&1:masks[k]|=1<<i
    return [(j,*angle(j),*values)for j,values in enumerate(states)]
def highlights(b,rows):
    if b==75:return [list(rows[j])for j in [0,500,1000]]
    def reveal(m):return [j for j in range(62)if m>>j&1]
    desc=[]
    for j,p,q,s,t,f in rows:
        current=[reveal(s),reveal(t),reveal(f)]
        if not desc or desc[-1][1:]!=current:desc.append([j,*current])
    return desc
