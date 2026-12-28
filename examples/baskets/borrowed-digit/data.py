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

N=10000
PLAN=(58,1724,5234,8281,9942)
def readings(ts=PLAN,digits=10):
    return [tuple(round(z*10**digits) for z in joint(R(i,N))) for i in ts]
def search():
    # Only a way to choose times. No optimality assumption in either proof.
    def score(j,i):
        x,y=joint(R(i,N))
        a,b=x*10**10,y*10**10
        return (-1)**j*(29*(a-round(a))-71*(b-round(b)))
    w=N//32
    return tuple(max(range(max(0,i-w),min(i+w,N)+1),key=lambda k:score(j,k))
                 for j,i in enumerate((0,1464,5000,8536,N)))

def reported(v,s,digits,ts=PLAN):
    def strict(x,y):return 2*abs(x*10**digits-y*s)<s
    return all(strict(x,y) for p,q in zip(v,readings(ts,digits),strict=True) for x,y in zip(p,q,strict=True))
def witnesses():
    a=[(10*x+2*(-1)**i,10*y-2*(-1)**i) for i,(x,y) in enumerate(readings(PLAN,11))]
    b=a[:];b[2]=(b[2][0],b[2][1]-1)
    return a,b
def ranges(P,width):
    return [(v-width,v+width) for pair in P for v in pair]
def bounds(block):
    def leg(i,j,sg,d=0):
        return block[j*2+d][sg>0]-block[i*2+d][sg<0]
    def triangle(i,j,k,s):
        return leg(j,k,s)*leg(i,j,s,1)-leg(i,j,-s)*leg(j,k,-s,1)
    def ray(i,j,s):
        return 5*leg(i,j,s,1)-2*leg(i,j,-s)
    require(all(min(leg(i,j,-1),leg(i,j,-1,1),ray(i,j,-1))>0 for i,j in combinations(range(5),2)),'legs')
    require(all(triangle(i,j,k,-1)>0 for i,j,k in combinations(range(5),3)),'areas')
    def first(s,f):
        return triangle(0,2,4,s)*triangle(1,2,3,s)*f(0,1,s)*f(3,4,s)
    def second(s,f):
        return triangle(0,1,2,s)*triangle(2,3,4,s)*f(0,4,s)*f(1,3,s)
    y=lambda i,j,s:leg(i,j,s,1)
    return second(1,y)-first(-1,y),second(-1,ray)-first(1,ray)
def slabs():
    P=[(x*16,y*16) for x,y in readings()]
    root=ranges(P,8)
    ids={0:'px',1:'py',8:'tx',9:'ty'}
    leaves=[]
    def visit(b,depth):
        a,q=bounds(b)
        if a<0<q:
            limits=[[v-P[i//2][i%2] for v in b[i]] for i in ids]
            leaves.append([limits,str(a),str(q)])
            return 'leaf'
        require(depth<16,'excess depth')
        choices=[]
        for i in ids:
            l,h=b[i]
            if (l+h)%2:continue
            mid=(l+h)//2
            ll=b[:];rr=b[:]
            ll[i]=l,mid;rr[i]=mid,h
            a1,a2=bounds(ll)[0],bounds(rr)[0]
            choices.append((-max(a1,a2),-min(a1,a2),i,mid,ll,rr))
        _,_,i,c,ll,rr=max(choices)
        return [ids[i],c,visit(ll,depth+1),visit(rr,depth+1)]
    tree=visit(root,0)
    require(len(leaves)==16 and sum(prod(h-l for l,h in x[0]) for x in leaves)==16**4,'partition volume')
    return tree,leaves
def shifts():
    for i in range(5):
        for d in (-1,1):
            p=list(PLAN);p[i]+=d
            yield tuple(p)
def cases():
    for d in range(15):yield f'{d}',readings(PLAN,d)
    for ts in shifts():yield 'tick'+str(next(j for j in ts if j not in PLAN)),readings(ts)
    yield 'quarters',readings((0,2500,5000,7500,N))
    yield 'previous',readings((0,1250,4440,8280,N))
def dataset():
    def strings(rows):return [list(map(str,row)) for row in rows]
    def record(z):
        letters=pattern(z)
        return dict(centers=strings(z),classes=[letters.count(c) for c in 'HEPD'],center=kind(z))
    return dict(plan=PLAN,reports={k:record(z) for k,z in cases()},witness=[strings(w) for w in witnesses()],cells=slabs()[1])
def numbers(src,key):
    ls=[line.split(':=')[-1] for line in src.splitlines() if line.startswith(('def '+key+' ','Definition '+key+' '))]
    require(len(ls)==1,key)
    return tuple(map(int,re.findall(r'-?\d+',ls[0])))
def validate():
    require(search()==PLAN,'schedule')
    print('PASS five exact argmax choices',PLAN,'per',N)
    source=[joint(R(i,N)) for i in PLAN]
    require(fit(source)==(5,[290,-1623,-245,-198825,274110,-131857839]),'parent conic')
    for d in range(15):
        require(reported(source,1,d),'rounding tie')
    print('PASS exact source coordinates and parent conic')
    tree,leaves=slabs()
    a,q=bounds(ranges([(16*x,16*y) for x,y in readings()],8))
    require(a>=0,'unpartitioned test')
    print('Before subdivision upper bound on A',a)
    print('PASS 16 leaves. Largest A upper bound',max(int(x[1]) for x in leaves))
    print('Smallest Q(5,2) lower bound',min(int(x[2]) for x in leaves))
    a,q=bounds(ranges(readings(PLAN,12),1))
    require(a<0<q,'fine interval')
    print('PASS enlarged 12-place envelope',a,q)
    a,b=witnesses()
    for pts,letter in [(a,'H'),(b,'E')]:
        require(kind(pts)==exactfit(pts)==letter,'twin')
        require([d for d in range(15) if reported(pts,UNIT,d)]==[*range(10),11],'witness precision')
    print('PASS same two strict alternatives at 0..9 and 11 from exact row reduction')
    for lang,ext in [('lean','lean'),('rocq','v')]:
        s=(ROOT/lang/('TenReports.'+ext)).read_text()
        require([numbers(s,'center'+i) for i in 'pqrst']==readings(PLAN,12),'finer')
        require([numbers(s,'read'+i) for i in 'pqrst']==readings(),'ten')
        require([numbers(s,'twin'+str(i)) for i in range(5)]==a and numbers(s,'alternate')==b[2],'coarse table')
        def tokens(t):
            if t=='leaf':return ['leaf']
            return [t[0],str(t[1])]+tokens(t[2])+tokens(t[3])
        part=s.split(' partition :',1)[1].split(':=',1)[1].split('LeafLaw')[0]
        require(re.findall(r'px|py|tx|ty|leaf|-?\d+',part)==tokens(tree),'partition in '+lang)
    print('PASS independent reconstruction of both tables and every split')
    ui=dataset()
    require(json.loads((ROOT/'examples/reports.json').read_text())==json.loads(json.dumps(ui)),'offline exhibits')
    for k,z in cases():
        require(kind(z)==exactfit(z),'center '+k)
        h,e,p,d=ui['reports'][k]['classes']
        if k.startswith('tick'):require(h*e>0,'neighbor '+k)
        if k in ('10','12','13','14'):require(h==1024,'corners')
        print(f'{k:>9}',kind(z),'H E P D',h,e,p,d)
    print('PASS all ten single-tick neighbor changes admit both kinds among their corners.')
    print('The corners are controls. The paired ordered-ring proof treats the full continuum.')
if __name__=='__main__':validate()
