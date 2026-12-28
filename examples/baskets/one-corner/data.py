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

from math import isqrt
# Normalize the clearance to 1e-18 ticks.
T=10**18
def poly(r):
 x=1117906717836720*T*T+938082390840*T*r+220085019*r*r
 y=-114726784278288*T*T+652213807728*T*r-119305347*r*r
 d=1324473818080*T*T-620267928*T*r-988036*r*r
 return x,y,d
def near(t,S):
 x,y,d=poly(t)
 return [(2*S*w+d)//(2*d) for w in [x,y]]
def first(y2,S):
 # least r at which 2S*y(r)>y2
 a=-119305347*(2*S)+988036*y2
 b=(652213807728*(2*S)+620267928*y2)*T
 c=(-114726784278288*(2*S)-1324473818080*y2)*T*T
 if a>=0:raise ValueError
 p=(b-isqrt(b*b-4*a*c))//(-2*a)
 return p if a*p*p+b*p+c>0 else p+1
def best(i,r,S,width=1500):
 sg=(-1)**i
 j=near(r,S)[1]
 h=None
 for y in range(j-width,j+width+1):
    t=first(2*y-sg,S)-(sg<0)
    if t<0 or t>T:continue
    X,Y,D=poly(t)
    u=(2*S*X+D)//(2*D)
    xerr=(2*u+sg)*D-2*S*X
    yerr=(2*y-sg)*D-2*S*Y
    v=sg*(29*xerr-71*yerr)
    if h is None or v*h[1]<D*h[0]:
        h=v,D,t,u,y
 return h[2]
def sample(S,width=1500):
 ts=[best(i,r,S,width) for i,r in enumerate([0,146447*10**12,T//2,853553*10**12,T])]
 pts=[near(t,S) for t in ts]
 return ts,pts

def bracket_cell(P,S,t):
    x,y=P
    def leaf(p,d):
        l=max(0,t-T//S*8);r=min(T,t+T//S*8)
        while r>l:
            m=(l+r)//2
            a=poly(m)
            if 2*S*a[d]>p*a[2]:r=m
            else:l=m+1
        return l
    return max(leaf(2*x-1,0),leaf(2*y-1,1)),min(leaf(2*x+1,0),leaf(2*y+1,1))-1
def ticks(n,w):
    ts,p=sample(10**n,w)
    ranges=[bracket_cell(k,10**n,t)for t,k in zip(ts,p)]
    k=min(k for k in range(19) if all((l+10**(18-k)-1)//10**(18-k) <= h//10**(18-k) for l,h in ranges))
    step=10**(18-k)
    plan=[max((l+step-1)//step,min(h//step,(h+l+step)//(2*step)))for l,h in ranges]
    require([near(j*step,10**n)for j in plan]==p,'cell mismatch')
    return k,plan,p,[(u-l, min(u-j*step,j*step-l))for (l,u),j in zip(ranges,plan)]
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

SCHEDULES=[[45882792291,1498291260676,5033357318844,8489302964155,9941682797583],[125422460,1464281294940,4999687846600,8535492318420,9999700114850],[927840,1464472218010,4999997710630,8535531182120,9999999385800]]
DIV=10**13
def readings(ticks,d):
    return [tuple(round(x*10**d) for x in joint(R(t,DIV)))for t in ticks]
def worst(pts,scale=2):
    return [(scale*x+(-1)**i,scale*y-(-1)**i)for i,(x,y) in enumerate(pts)]
def cases():
    for j,ts in enumerate(SCHEDULES):
        for d in range(15):
            yield f'{j+7} at {d}',readings(ts,d)
def rivals(ts):
    w=[(10*x,10*y) for x,y in readings(ts,11)]
    return w,[(x+3*(-1)**i,y-3*(-1)**i)for i,(x,y) in enumerate(w)]
def witnesses():
    for ts in SCHEDULES:yield from rivals(ts)
def share(pts,ticks,n):
    A=readings(ticks,n)
    return all(2*abs(x*10**n-z*UNIT)<UNIT for p,q in zip(pts,A,strict=True)for x,z in zip(p,q,strict=True))
def masks(pts):
    out=[]
    for i in range(1024):
        out.append(certificate([(2*x+(1 if i>>(2*k)&1 else -1),2*y+(1 if i>>(2*k+1)&1 else -1))for k,(x,y)in enumerate(pts)])[0])
    return out
def dataset():
    packet=[]
    for j,ts in enumerate(SCHEDULES):
        rec=[]
        for n in range(15):
            p=readings(ts,n)
            seq=pattern(p)
            rec.append(dict(points=[[str(t)for t in pair] for pair in p],center=kind(p),H=seq.count('H'),E=seq.count('E')))
        packet.append(dict(target=j+7,times=ts,rows=rec))
    return packet
def validate():
    tables=dataset()
    require(json.loads((ROOT/'examples/schedules.json').read_text())==tables,'interactive data')
    for j,ts in enumerate(SCHEDULES):
        digit=j+7
        k,plan,p,widths=ticks(digit,[30000,1500,150][j])
        require([x*10**(13-k) for x in plan]==ts and readings(ts,digit)==[tuple(t)for t in p],'exact search')
        print('Target',digit,'ticks per 10^13',ts)
        print('Narrowest clearance to a cell exit on the 10^-18 search grid',min(x[1]for x in widths),'ticks')
        require(fit([joint(R(i,DIV))for i in ts])==(5,[290,-1623,-245,-198825,274110,-131857839]),'parent')
        stamps=[[i,*a,*b,*c]for i,a,b,c in zip(ts,readings(ts,digit),readings(ts,12),rivals(ts)[0],strict=True)]
        for ext,lang in [('lean','lean'),('v','rocq')]:
            src=(ROOT/lang/('DialSets.'+ext)).read_text()
            for pos,row in enumerate(stamps):
                entry=re.search(r's'+str(digit)+str(pos)+r' : Stamp :=\s*mark ([^\n]+)',src)
                require(entry and list(map(int,re.findall(r'-?\d+',entry[1])))==row,'source schedule')
        for n in (digit,12):
            pts=readings(ts,n);scale=2 if n==digit else 1
            slack=interval_audit(pts,scale)
            corner=worst(pts,scale)
            require(exactfit(corner)==kind(corner)=='H' and certificate(corner)[0]<0,'limiting fit')
            print('PASS',n,'places. Minimum lower bound on the change coefficients',slack)
        values=masks(p);top=certificate(worst(p))[0]
        require(max(values)==top<0 and values.count(top)==1 and values.index(top)==409,'top')
        for i,x in enumerate(values):
            for bit in range(10):
                if ((i^409)>>bit)&1:require(values[i^(1<<bit)]>x,'edge orientation')
        print('PASS unique highest A at corner 409. All 5120 single-bit edges strictly increase toward it.')
        for w,letter in zip(rivals(ts),'HE'):
            require(kind(w)==exactfit(w)==letter,'rival')
            require(all(share(w,ts,n)for n in range(12)if n!=digit),'rival coexistence')
        print('PASS exact rival pair at every lower report except',digit,'up through eleven.')
        print('Hyperbola corners by precision 0..14',[r['H'] for r in tables[j]['rows']])
    print('The scripts examine fixed ranges. The paired proofs cover the interiors and every higher precision.')
if __name__=='__main__':validate()
