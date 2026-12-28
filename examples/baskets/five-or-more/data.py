"""Independent labels and concrete schedule examples for the all-count theorem."""
from fractions import Fraction as R
from functools import lru_cache
from itertools import combinations,product
import json
from kernel import ROOT,require
BASE=10**13
PLAN=[[45882792291,1498291260676,5033357318844,8489302964155,9941682797583],[125422460,1464281294940,4999687846600,8535492318420,9999700114850],[927840,1464472218010,4999997710630,8535531182120,9999999385800],[58000000000,1724000000000,5234000000000,8281000000000,9942000000000],[0,1250000000000,4440000000000,8280000000000,10000000000000]]
def joint(r):
    w=1-R(497,1396)*r
    A,B,G,H=641-w,148+w,396-w,438+w
    L=308*A-379*B
    K=874*H+1078*G
    T=2*(A*H+B*G)
    return (G*L+A*K)/T,(H*L-B*K)/T

def tri(p,q,r):return (q[0]-p[0])*(r[1]-p[1])-(q[1]-p[1])*(r[0]-p[0])
def direction(group,i,j,v):
    x,y=group[i];u,w=group[j]
    return (u-x)*v[1]-(w-y)*v[0]
def certificate(points):
    # Original basis, opposite pairs of lines. Independent of the affine chart in Rust.
    p,q,r,s,t=points
    T=lambda i,j,k:-tri(points[i],points[j],points[k])
    u=T(0,2,4)*T(1,2,3);v=T(0,1,2)*T(2,3,4)
    def top(z):
        h=lambda i,j:direction(points,i,j,z)
        return u*h(0,1)*h(4,3)+v*h(0,4)*h(1,3)
    a=top((1,0));c=top((0,1));b=top((1,1))-a-c
    det=u*v*T(0,1,4)*T(0,1,3)*T(0,3,4)*T(1,3,4)*(u+v)
    return a,b,c,det
def kind(points):
    a,b,c,det=certificate(points)
    disc=b*b-4*a*c
    return 'D' if det==0 else 'H' if disc>0 else 'E' if disc<0 else 'P'
def interval_audit(P,mul2):
 def pt(x,y):return ((mul2*x-1,mul2*x+1),(mul2*y-1,mul2*y+1))
 def add(a,b):return a[0]+b[0],a[1]+b[1]
 def sub(a,b):return a[0]-b[1],a[1]-b[0]
 def mul(a,b):
  v=[x*y for x in a for y in b];return min(v),max(v)
 def dx(p,q):return sub(q[0],p[0])
 def dy(p,q):return sub(q[1],p[1])
 def turn(p,q,r):return sub(mul(dx(q,r),dy(p,q)),mul(dx(p,q),dy(q,r)))
 boxes=[pt(*a) for a in P]
 slacks=[]
 for i,Z in enumerate(boxes):
    p,q,r,s=boxes[:i]+boxes[i+1:]
    c=mul(turn(p,q,r),dy(q,s));d=mul(turn(q,r,s),dy(p,q))
    def f(g):
        return sub(mul(c,mul(g(r,s),dy(p,Z))),mul(d,mul(g(p,r),dy(s,Z))))
    k=f(dx);l=add(sub(k,mul(c,turn(r,s,Z))),mul(d,turn(p,r,Z)))
    slacks.extend([f(dy)[0],l[0]])
 require(min(slacks)>0 and min(turn(*t)[0] for t in combinations(boxes,3))>0,'sign checks')
 return min(slacks)


@lru_cache(None)
def packet(t,n):
    a=joint(t)
    p=tuple(round(x*10**n) for x in a)
    require(all(2*abs(x*10**n-c)<=1 for x,c in zip(a,p)),'bad center')
    return p

def committee(m,n,equal=False):
    if equal or m<5 or n<7:
        return [R(i,max(m-1,1)) for i in range(m)]
    row=PLAN[min(n,11)-7]
    points=[R(x,BASE) for x in row]
    # A picture-friendly extension. Inserting anywhere retains the five
    # selected moments and the five-box implication.
    while len(points)<m:
        i=max(range(1,len(points)),key=lambda i:points[i]-points[i-1])
        points.insert(i,(points[i-1]+points[i])/2)
    return points

def pair(p,q):
    x,y=p;r,s=q
    if x==r:return 1,0,-2*x
    return y-s,r-x,2*(x*s-r*y)
def two_lines(points):
    p,q,r,s=(points+[(0,0)]*4)[:4]
    a,b,c=pair(p,q);d,e,f=pair(r,s)
    A,B,C,D,E,F=a*d,a*e+b*d,b*e,a*f+c*d,b*f+c*e,c*f
    require((A,B,C)!=(0,0,0) and A*E*E-B*D*E+C*D*D+(B*B-4*A*C)*F==0,'singular pair')
    for x,y in points:
        require(4*A*x*x+4*B*x*y+4*C*y*y+2*D*x+2*E*y+F==0,'incidence')

def yield_designs():
    for n in range(16):
        for m in range(1,33):
            for eq in [False,True]:
                ts=committee(m,n,eq)
                yield m,n,eq,ts
def snippets():
    return dict(scale=BASE,clocks=PLAN,lower=[[x,y] for x,y in [[422019183232053,-43310325471212],[422088164855358,-43282083348803],[422264298972387,-43210005406802],[422476499928543,-43123232985368],[422571611193718,-43084363410369]]])
def validate():
    require(json.loads((ROOT/'examples/anchors.json').read_text())==snippets(),'browser clocks')
    for d,ts in enumerate(PLAN,7):
        points=[packet(R(i,BASE),d)for i in ts]
        w=[(2*x+(-1)**j,2*y-(-1)**j)for j,(x,y)in enumerate(points)]
        require(kind(w)=='H' and certificate(w)[0]<0,'sign')
        print('PASS target',d,'smallest positive change bound',interval_audit(points,2))
    z=snippets()['lower']
    for p,i in zip(z,PLAN[-1]):
        require(all(abs(v*500000000000-q)<=R(1,2)for v,q in zip(joint(R(i,BASE)),p)),'tail')
    w=[(x+(-1)**j,y-(-1)**j) for j,(x,y)in enumerate(z)]
    require(kind(w)=='H' and certificate(w)[0]<0,'tail angle')
    print('PASS enlarged envelope for all finer readings',interval_audit(z,1))
    plans=0
    for m,n,e,ts in yield_designs():
        require(len(ts)==len(set(ts))==m and ts==sorted(ts) and 0<=min(ts)<=max(ts)<=1,'schedule')
        if m>=5 and n>=7 and not e:
            require(set(committee(5,n)).issubset(ts),'lost a sample')
        pairs=[packet(t,n)for t in ts]
        if m<=4:two_lines(pairs)
        plans+=1
    print('PASS',plans,'sample grids through 32 readings and 15 decimal places.')
    pts=list(product(range(-1,2),repeat=2))
    for z in product(pts,repeat=4):two_lines(list(z))
    print('PASS 6561 point quadruples including all repetitions on a 3 by 3 grid.')
    print('The formulas for all finite counts are proved separately. An equally spaced failure does not rule out every schedule.')
if __name__=='__main__':validate()
