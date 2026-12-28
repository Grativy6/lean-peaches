"""Exact independent reconstruction and an audit of the sharp timing boundary."""
from fractions import Fraction as R
from math import gcd,lcm,isqrt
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
def pattern(points):
    out=[]
    for mask in range(1024):
        def sign(pos):return 1 if (mask>>pos)&1 else -1
        loc=[(2*x+sign(2*i),2*y+sign(2*i+1)) for i,(x,y) in enumerate(points)]
        out.append(kind(loc))
    return ''.join(out)

N=10000
PLAN=(58,1724,5234,8281,9942)
def readings(ts=PLAN,digits=10):
    return [tuple(round(z*10**digits) for z in joint(R(i,N))) for i in ts]

FEMTO=10**15
CLOCK=(225856570179758560000000000000000000000,
       11967159282897872341179393600000000000,
       4088914826036653396)

def budget(t):
    a,b,c=CLOCK
    return a-b*t-c*t*t

def times():
    return [R(i,N) for i in PLAN]
def record(t):
    return tuple(round(v*10**10)for v in joint(t))
def changed():
    pts=readings()
    pts[-1]=(pts[-1][0],pts[-1][1]-1)
    return pts
def rivals():
    return [[(16*x+m*(-1)**i,16*y-m*(-1)**i)for i,(x,y) in enumerate(changed())]for m in [0,7]]
def same(z,ref):
    return all(2*abs(x*10**10-y)<1 for x,y in zip(z,ref))
def check_polys(r):
    # Obtain three values from the line intersection, without the formal
    # polynomial expansion. Return homogeneous X, Y and a positive D.
    base=1396*FEMTO
    w=base-497*r
    x,y,z,h=641*base-w,148*base+w,396*base-w,438*base+w
    l=x*308-y*379;j=h*874+z*1078
    return z*l+x*j,h*l-y*j,2*(x*h+y*z)
def power(fp):
    a,b,c=fp(0),fp(1),fp(-1)
    require((b+c)%2==0,'nonintegral coefficient')
    return a,(b-c)//2,(b+c)//2-a
def minimum(coeff):
    a,b,c=coeff
    v=[a-19*b+361*c,a+19*b+361*c]
    if c>0 and abs(b)<38*c:v.append(a-R(b*b,4*c))
    return min(v)
def intervals(i):
    nominal=i*10**11
    p=record(R(i,N))
    def margins(t):
        x,y,d=check_polys(nominal+t)
        m,n=p
        a=2*(10**10*x-m*d)
        b=2*(10**10*y-n*d)
        return d,d+a,d-a,d+b,d-b,3*d+b
    return [power(lambda h:margins(h)[k])for k in range(6)]
def precision():
    a,b,c=CLOCK
    s=10**18
    i=(isqrt((b*b+4*a*c)*s*s)-b*s)//(2*c)
    require(budget(R(i,s))>0>budget(R(i+1,s)),'cutoff bracket')
    return i,i+1,s
def dataset():
    bounds=precision()
    return dict(terms=list(map(str,CLOCK)),ticks=PLAN,bracket=list(map(str,bounds)),
                centers=[list(map(str,p)) for p in readings()],
                changed=[list(map(str,p)) for p in changed()],
                intervals=[[[str(x) for x in terms] for terms in intervals(i)]for i in PLAN],
                witnesses=[[[str(v)for v in p]for p in z]for z in rivals()])
def check():
    b=precision()
    print('Threshold lies strictly between',b[0],'and',b[1],'in units of 10^-33 of the sweep.')
    print('Quadratic F(d) = a - b*d - c*d*d, coefficients',*CLOCK)
    require(intervals(9942)[3]==(CLOCK[0],CLOCK[1],-CLOCK[2]),'last y')
    for i in PLAN:
        p=intervals(i)
        for k,terms in enumerate(p):
            if k==5 and i!=9942:continue
            if i==9942 and k==3:continue
            require(minimum(terms)>0,(i,k))
        print('PASS exact quadratic minima, tick',i,'including endpoints and any interior vertex')
    for j in range(5):
        for t in [-19,-18,0,18,19]:
            r=times()[j]+R(t,FEMTO)
            xy=joint(r);x,y,z=check_polys(r*FEMTO)
            require(xy==(R(x,z),R(y,z)),'model')
            require(record(r)==(changed()[j] if j==4 and t==-19 else readings()[j]),'test point')
    for t,out in [(b[0],readings()),(b[1],changed())]:
        require(record(times()[-1]-R(t,b[2]*FEMTO))==out[-1],'last label')
    for tag,pts in zip('HE',rivals()):
        require(all(same((R(x,16*10**10),R(y,16*10**10)),ref) for (x,y),ref in zip(pts,changed(),strict=True)),'interior')
        require(kind(pts)==exactfit(pts)==tag,'type')
        print('PASS proper',tag,'strict interior, exact rank five. Translated coefficients A, B, C and determinant',*certificate(pts))
    letters=pattern(changed())
    require(letters.count('E')==6 and letters.count('H')==1018,'corner comparisons')
    require(pattern(readings())=='H'*1024,'initial')
    print('Corner labels, initial H 1024 E 0, adjacent H 1018 E 6.')
    for lang,ext in [('lean','lean'),('rocq','v')]:
        src=(ROOT/lang/('ClockData.'+ext)).read_text()
        for key,constant in zip(['offset','rate','bow','unitTime'],[*CLOCK,FEMTO]):
            match=re.search(r'(?:def|Definition) '+key+r' : Zed :=\s*(\d+)',src)
            require(match and int(match[1])==constant,key)
    require(json.loads((ROOT/'examples/timing.json').read_text())==json.loads(json.dumps(dataset())),'display data')
    print('PASS exact independent reconstruction and both source constant checks.')
if __name__=='__main__':check()
