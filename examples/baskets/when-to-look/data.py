"""Exact independent reconstruction and a reproducible schedule search."""
from fractions import Fraction as R
from math import gcd,lcm,prod
from itertools import combinations,product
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

ORIGINAL=(0,250,500,750,1000)
PLAN=(0,125,444,828,1000)
BASE=10**11
def times(m):return (0,125,m,828,1000)
def readings(ts=PLAN,digits=11):
    return [tuple(round(z*10**digits) for z in joint(R(i,1000))) for i in ts]

def bounds(P):
    # Integer centers in units where the radius of each closed box is one.
    def diff(i,j,mode):
        dx,dy=(P[j][z]-P[i][z] for z in range(2))
        return (dx,dy,dx-2*dy)[mode]
    def T(i,j,k,s):
        return (diff(j,k,0)+2*s)*(diff(i,j,1)+2*s)-(diff(i,j,0)-2*s)*(diff(j,k,1)-2*s)
    def first(mode,s):
        off=2*s*(1 if mode==1 else 3)
        return T(0,2,4,s)*T(1,2,3,s)*(diff(0,1,mode)+off)*(diff(3,4,mode)+off)
    def second(mode,s):
        off=2*s*(1 if mode==1 else 3)
        return T(0,1,2,s)*T(2,3,4,s)*(diff(0,4,mode)+off)*(diff(1,3,mode)+off)
    good=all(diff(i,j,k)>(6 if k==2 else 2) for i,j in combinations(range(5),2) for k in range(3))
    good=good and all(T(*abc,-1)>0 for abc in combinations(range(5),3))
    required=first(1,-1)-second(1,1)
    diagonal=second(2,-1)-first(2,1)
    return good and min(required,diagonal)>0,required,diagonal

def certify(ts):
    return bounds([(2*x,2*y) for x,y in readings(ts)])
def search():
    # Heuristic only. Rank the projected signed remainders, with alternating
    # preference for the three interior measurements. All acceptance uses integers.
    def score(i):
        x,y=joint(R(i,1000))
        return 29*(x*BASE-round(x*BASE))-71*(y*BASE-round(y*BASE))
    top=[sorted(range(j-80,j+81),key=score,reverse=j==500)[:4] for j in (150,500,850)]
    accepted=[]
    for a,b,c in product(*top):
        plan=(0,a,b,c,1000)
        ok,s,t=certify(plan)
        if ok:accepted.append(plan)
    return top,accepted

def reported(v,s,digits,ts=PLAN):
    def strict(x,y):return 2*abs(x*10**digits-y*s)<s
    return all(strict(x,y) for p,q in zip(v,readings(ts,digits),strict=True) for x,y in zip(p,q,strict=True))
def witnesses():
    a=readings(PLAN,12)
    a[2]=(a[2][0],-86420010813616)
    b=a[:];b[2]=(b[2][0],b[2][1]-1)
    return a,b
def perturbed(m):
    pts=readings(times(m))
    z=[(20*x+(-1)**i*9,20*y-(-1)**i*9) for i,(x,y) in enumerate(pts)]
    return pts,z

def sweep():
    raw=[]
    for m in range(126,828):
        p=readings(times(m))
        letters=pattern(p)
        h,e,bad=letters.count('H'),letters.count('E'),letters.count('D')+letters.count('P')
        ok=certify(times(m))[0]
        require(not ok or h==1024,'contradictory corner and interval tests')
        raw.append([h,e,bad,int(ok)])
    return raw
def dataset():
    top,winners=search()
    return dict(plan=PLAN,shortlist=top,winners=winners,
        centers=[list(map(str,p)) for p in readings()],scan=sweep())
def numbers(src,key):
    ls=[line.split(':=')[-1] for line in src.splitlines() if line.startswith(('def '+key+' ','Definition '+key+' '))]
    require(len(ls)==1,key)
    return tuple(map(int,re.findall(r'-?\d+',ls[0])))
def validate():
    top,winners=search()
    require(winners[0]==PLAN and len(winners)==9,'first certificate')
    print('PASS shortlist',top,'candidates',4**3,'accepted',len(winners),'first',PLAN)
    require(fit([joint(R(j,1000)) for j in PLAN])==(5,[290,-1623,-245,-198825,274110,-131857839]),'parent conic')
    for ts in [PLAN,ORIGINAL,times(443),times(445)]:
        require(reported([joint(R(j,1000)) for j in ts],1,11,ts),'rounding edge')
    for digits in range(13):
        require(reported([joint(R(j,1000)) for j in PLAN],1,digits),'exact source')
        require(exactfit(readings(PLAN,digits))==kind(readings(PLAN,digits)),'direct center')
    for name,(ok,slack1,slack2) in [('eleven',certify(PLAN)),('twelve and later',bounds(readings(PLAN,12)))]:
        require(ok,'nonpositive interval')
        print('PASS',name,'bounds on Q(1,0) and Q(2,1)',-slack1,slack2)
    a,b=witnesses()
    for pts,letter in [(a,'H'),(b,'E')]:
        require(kind(pts)==exactfit(pts)==letter,'twin')
        require(all(reported(pts,UNIT,d) for d in range(11)),'coarse precision')
        require(not reported(pts,UNIT,11),'eleven')
    print('PASS opposite types strictly inside all coarse reports 0..10')
    c,e=perturbed(445)
    require(reported(e,20*BASE,11,times(445)) and exactfit(e)=='E' and exactfit(c)=='H','one tick control')
    for lang,ext in [('lean','lean'),('rocq','v')]:
        gs=(ROOT/lang/('TimedGuard.'+ext)).read_text()
        rs=(ROOT/lang/('TimedReports.'+ext)).read_text()
        require([numbers(gs,'center'+i) for i in 'pqrst']==readings(PLAN,12),'finer')
        require([numbers(gs,'read'+i) for i in 'pqrst']==readings(),'eleven')
        require([numbers(rs,'twin'+str(i)) for i in range(5)]==a and numbers(rs,'alternate')==b[2],'coarse table')
        require([numbers(rs,'late'+str(i)) for i in range(5)]==c and [numbers(rs,'shift'+str(i)) for i in range(5)]==e,'one tick')
    print('PASS both source tables, neighboring fits and exact geometry')
    ui=dataset()
    require(json.loads((ROOT/'examples/scan.json').read_text())==json.loads(json.dumps(ui)),'UI scan')
    scan=ui['scan']
    require(len(scan)==702 and [i+126 for i,r in enumerate(scan) if r[3]]==[421,444,495,537],'scan')
    print('PASS middle ticks 126..827. Interval bound',sum(r[3] for r in scan),
          'all corners H, interval inconclusive',sum(r[0]==1024 and not r[3] for r in scan),
          'a corner rules it out',sum(r[0]<1024 for r in scan))
    print('Only tick 444 is submitted to the full paired universal proof.')
if __name__=='__main__':validate()
