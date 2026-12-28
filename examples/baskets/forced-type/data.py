"""Independent analytic reader for the five exact joint positions."""
from fractions import Fraction as R
from math import gcd,lcm,prod
from itertools import combinations
import re,json
from verify import ROOT,require
UNIT=10**12
def joint(r):
    w=1-R(497,1396)*r
    A,B,G,H=641-w,148+w,396-w,438+w
    L=308*A-379*B
    K=874*H+1078*G
    T=2*(A*H+B*G)
    return (G*L+A*K)/T,(H*L-B*K)/T

def row(p):
    x,y=p
    return [x*x,x*y,y*y,x,y,R(1)]

def fit(points):
    # Find a null vector of the evaluation matrix by exact row reduction.
    m=list(map(row,points))
    pivots=[]
    for j in range(6):
        pivot=next((i for i in range(len(pivots),len(m)) if m[i][j]),None)
        if pivot is None:continue
        n=len(pivots)
        m[n],m[pivot]=m[pivot],m[n]
        v=m[n][j]
        m[n]=[x/v for x in m[n]]
        for i,r in enumerate(m):
            if i!=n:m[i]=[x-r[j]*y for x,y in zip(r,m[n],strict=True)]
        pivots.append(j)
    if len(pivots)!=5:return len(pivots),[]
    free=next(j for j in range(6) if j not in pivots)
    q=[R(1)]*6
    for i,j in enumerate(pivots):q[j]=-m[i][free]
    scale=lcm(*(a.denominator for a in q))
    v=[int(a*scale) for a in q]
    g=gcd(*v)*(1 if next(x for x in v if x)>0 else -1)
    return 5,[x//g for x in v]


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
def exactfit(points):
    rank,values=fit([tuple(map(R,z)) for z in points])
    if rank!=5:return 'D'
    a,b,c,d,e,f=values
    disc=b*b-4*a*c
    det=4*a*c*f+b*d*e-a*e*e-c*d*d-b*b*f
    require(all(sum(v*s for v,s in zip(row(p),values))==0 for p in points),'bad null vector')
    return 'D' if not det else 'H' if disc>0 else 'E' if disc<0 else 'P'
def centers(digits):
    return [tuple(round(t*10**digits) for t in joint(R(j,4))) for j in range(5)]
def twins(shift):
    tab=[(10*x,10*y) for x,y in centers(11)]
    x,y=tab[2]
    tab[2]=x,y-shift
    return tab
def pattern(points):
    out=[]
    for mask in range(1024):
        def sign(pos):return 1 if (mask>>pos)&1 else -1
        loc=[(2*x+sign(2*i),2*y+sign(2*i+1)) for i,(x,y) in enumerate(points)]
        out.append(kind(loc))
    return ''.join(out)
def dataset():
    out=[]
    for d in range(15):
        p=centers(d)
        ch=pattern(p)
        hits=[ch.count(c) for c in 'HEPD']
        out.append(dict(places=d,points=[[str(x),str(y)] for x,y in p],center=kind(p),counts=hits))
    return {'rows':out,'twins':[[str(x),str(y)] for x,y in twins(3)],
        'sweep':[kind(twins(j)) for j in range(-5,6)]}
def in_open(p,den,d):
    return all(2*abs(x*10**d-y*den)<den for a,b in zip(p,centers(d),strict=True)
           for x,y in zip(a,b,strict=True))
def validate():
    true=[joint(R(j,4)) for j in range(5)]
    require(fit(true)==(5,[290,-1623,-245,-198825,274110,-131857839]),'wrong parent curve')
    require(exactfit(true)=='H','original')
    for d in range(15):
        require(in_open(true,1,d),d)
        require(exactfit(centers(d))==kind(centers(d)),d)
    for i in (3,4):
        v=twins(i)
        require(kind(v)==exactfit(v)==('H' if i==3 else 'E'),'rivals')
        require(all(in_open(v,UNIT,d) for d in range(12)),i)
        require(not in_open(v,UNIT,12),'twins are outside new observation')
        print('PASS y numerator',v[2][1],'type',kind(v),'inside every open square through 11')
    require(all(exactfit(twins(j))==kind(twins(j)) for j in range(-5,6)),'sweep')
    for k in [12,13,14,30,100,501]:
        gain=10**(k-12)
        require(all(2*abs(x-y*gain)+1<=2*gain
                 for p,q in zip(centers(k),centers(12)) for x,y in zip(p,q)),'enclosure')
    for lang,ext in [('lean','lean'),('rocq','v')]:
        a=(ROOT/lang/('Guard.'+ext)).read_text()
        b=(ROOT/lang/('Reports.'+ext)).read_text()
        def coords(s,key):
            lines=[l for l in s.splitlines() if l.startswith(('Definition '+key+' ','def '+key+' '))]
            require(len(lines)==1,key)
            return tuple(map(int,re.findall(r'-?\d+',lines[0].split(':=')[-1])))
        require([coords(a,'center'+k) for k in 'pqrst']==centers(12),lang)
        require([coords(b,'twin'+str(j)) for j in range(5)]==twins(3),lang)
        require(coords(b,'alternate')==twins(4)[2],lang)
    print('PASS original hyperbola, 15 center classifications, all 11 displayed shifts, 6 inclusion checks and both source tables')
    require(json.loads((ROOT/'examples/rows.json').read_text())==dataset(),'UI data drift')
if __name__=='__main__':validate()
