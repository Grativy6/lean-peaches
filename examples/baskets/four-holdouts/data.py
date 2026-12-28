"""Construct both conic witnesses, independently certify exclusions and count schedules."""
from fractions import Fraction as R
from math import gcd,lcm
import json,re
from verify import ROOT,require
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


S=10**12
I=range(49)
POOL=sorted(set(range(0,49,4))|set(range(0,49,3)))
def cell(v,lo=0,hi=11):
    z=[(round(v*10**d)*(10**(12-d)), 5*10**(11-d)) for d in range(lo,hi+1)]
    return max(x-r for x,r in z),min(x+r for x,r in z)
def region(i,lo=0,hi=11):
    return [cell(v,lo,hi) for v in joint(R(i,48))]
def prism(x,y):
    L=(1000000*(y+R(863949,10000))-409034*(x-R(84459,100)))/120
    M=(x-R(84459,100))*2
    H=290*x*x-1623*x*y-245*y*y-198825*x+274110*y-131857839
    return H*10**6,L*L,L*M,L,M,1
def exact(a,b,c,d,anchor):
    def f(x,y):return sum(s*t for s,t in zip(prism(x,y),[1,a,b,c,d,0]))
    X,Y,K=anchor
    e=-f(R(X,K),R(Y,K))
    z=f(0,0);u,v=f(1,0),f(0,1)
    AA=(f(-1,0)+u-2*z)/2;BB=f(1,1)-u-v+z;CC=(f(0,-1)+v-2*z)/2
    cf=[AA,BB,CC,u-AA-z,v-CC-z,z+e];g=lcm(*(v.denominator for v in cf))
    cf=[int(v*g) for v in cf];g=gcd(*cf)
    return [v//g for v in cf],e
def raw(f,X,Y,K=1):
    a,b,c,d,e,h=f
    return (a*X+b*Y+d*K)*X+(c*Y+e*K)*Y+h*K*K
ANCHOR=(844590465733440,-86394703248041,S)
ELL,e0=exact(-27,12,-20,8,anchor=ANCHOR)
HYP=(290,-1623,-245,-198825,274110,-131857839)
ALT_ANCHOR=(844590465733444,-86394703248038,S)
REPL,e1=exact(R(-51,2),9,R(-75,4),7,ALT_ANCHOR)
def pt(j,B,con,anchor):
    A,C,L=anchor; a,b,c,d,e,f=con
    g=(2*a*A+b*C+d*L)*B+(b*A+2*c*C+e*L)*j
    h=a*B*B+b*B*j+c*j*j
    X,Y,T=A*h-B*g,C*h-j*g,L*h
    z=gcd(X,Y,T)*(1 if T>0 else -1)
    return X//z,Y//z,T//z
def found(i,con,anchor,D=10**19):
    x0,y0,t0=anchor
    (x,u),(y,v)=region(i,11 if con==ELL else 0)
    def contains(X,Y,K):
        return x*K<X*S<u*K and y*K<Y*S<v*K
    if contains(*anchor):return anchor,0
    r=0
    l=2**60
    while l-r>1:
        m=(l+r)//2
        X=x*(2**60)+(u-x)*m;Y=v*(2**60)-(v-y)*m
        if raw(con,X,Y,S*(2**60))<0:r=m
        else:l=m
    m=R(l+r,2)
    X=x*(2**60)+(u-x)*m;Y=v*(2**60)-(v-y)*m
    K=round(D*(Y-y0*(2**60))/(X-x0*(2**60)))
    for j in [K,K+1,K-1]:
        p=pt(j,D,con,anchor)
        if contains(*p) and raw(con,*p)==0:return p,j
    raise ValueError(i,K)

def coefficients(points):
    rank,co=fit(points)
    require(rank==5,'rank')
    return co if co[0]>0 else [-x for x in co]
def factors(cv):
    a,b,c,d,e,f=cv
    return b*b-4*a*c, 4*a*c*f+b*d*e-a*e*e-c*d*d-b*b*f
def rational(x,y):
    t=lcm(x.denominator,y.denominator)
    return int(x*t),int(y*t),t
def pairs(p):return R(p[0],p[2]),R(p[1],p[2])
def matches(a,b,d):
    g=10**d;mid=[round(v*g) for v in pairs(a)]
    return all(2*abs(v*g-u)<1 for p in [a,b] for v,u in zip(pairs(p),mid))

def bound(i):
    # Independent check using interval derivatives of the original ellipse.
    # Differentiate over the entire square and evaluate the maximizing corner.
    (lx,x),(y,uy)=region(i,11)
    a,b,c,d,e,f=ELL
    require(a<0 and b<0 and c<0,'signs')
    least_dx=2*a*x+b*uy+d*S
    greatest_dy=b*lx+2*c*y+e*S
    require(least_dx>0>greatest_dy,'monotonicity')
    return raw(ELL,x,y,S)
def dataset():
    out=[]
    for i in I:
        t=rational(*joint(R(i,48)))
        m=bound(i)
        r,j=found(i,REPL,ALT_ANCHOR)
        e,k=([],0) if m<0 else found(i,ELL,ANCHOR)
        out.append(dict(tick=i,original=i in POOL,arc=list(map(str,t)),old=list(map(str,e)),new=list(map(str,r)),
                        oldSlope=str(k),newSlope=str(j),upper=str(m)))
    return dict(rows=out,old=list(map(str,ELL)),new=list(map(str,REPL)),hyperbola=list(map(str,HYP)))
def tally(base,miss):
    # Count include/omit decisions, distinguishing whether the old rival has fallen.
    live=[1];lost=[0]
    for i in I:
        if i in base:continue
        live.append(0);lost.append(0)
        for k in reversed(range(1,len(live))):
            lost[k]+=lost[k-1]+(live[k-1] if i in miss else 0)
            if i not in miss:live[k]+=live[k-1]
    return live,lost

def verify_sources(D):
    for lang,ext in [('lean','lean'),('rocq','v')]:
        s=(ROOT/lang/('GridDuel.'+ext)).read_text()
        def src(name):
            return re.search(r'(?:def|Definition) '+name+r' .*?:=\n([^\n]+(?:\n   .*?)*)\n\n',s).group(1).rstrip('.')
        for name,f in [('grid',lambda r:True),('remain',lambda r:bool(r['old'])),('miss',lambda r:not r['old'])]:
            require([r['tick'] for r in D['rows'] if f(r)]==list(map(int,re.findall('tickT (\\d+)',src(name)))),name)
        require([int(src('next'+c)) for c in 'ABCDEF']==REPL,'new ellipse')
        require([int(src(n)) for n in ('anchorX','anchorY','lineScale')]==[*ALT_ANCHOR[:2],10**19],'new anchor')
        for name,n in [('old',44),('new',48)]:
            pairs0=re.findall(r'chooseZ \(eqB i (\d+)\) (\d+)',src(name+'Step'))
            require(len(pairs0)==n and [(str(r['tick']),r[name+'Slope']) for r in D['rows'] if r[name+'Slope']!='0']==pairs0,name)
    print('PASS both certificate tables agree with the fresh secant search.')
def validate():
    d=dataset()
    require(json.loads((ROOT/'examples/ledger.json').read_text())==d,'ledger')
    verify_sources(d)
    for field,conic,count,sign in [('arc',HYP,49,1),('old',ELL,45,-1),('new',REPL,49,-1)]:
        pts=[tuple(map(int,r[field])) for r in d['rows'] if r[field]]
        disc,det=factors(conic)
        require(len(pts)==count and sign*disc>0 and det!=0,'proper type')
        require(all(raw(conic,*p)==0 and p[2]>0 for p in pts),'incidence')
        require(coefficients([pairs(p) for p in pts])==[sign*x for x in conic],'exact recovered conic')
        print('PASS',field,'rank five from',count,'points. Discriminant',disc,'4det',det)
    misses=[]
    for r in d['rows']:
        i=r['tick'];a=tuple(map(int,r['arc']));n=tuple(map(int,r['new']))
        require(all(matches(a,n,j) for j in range(12)),'new rival')
        if r['old']:
            require(matches(a,tuple(map(int,r['old'])),11),'old points')
        else:
            require(int(r['upper'])<0,'corner miss')
            print('MISS',i,'upper bound on scaled E',r['upper'])
            misses.append(i)
    require(misses==[17,19,46,47],'four corners')
    print('PASS replacement fits all 49 squares at all precisions zero through eleven.')
    for base in [range(0,49,12),POOL]:
        a,b=tally(base,misses)
        require(not set(base).intersection(misses),'base')
        m=49-len(base)
        require(sum(a+b)==2**m and sum(a)==2**(m-4),'counts')
        require(a[m-4]>0 and sum(a[m-3:])==0,'worst case')
        print('Fixed',len(base),'optional',m,'all schedules',sum(a+b),'retain old',sum(a),
              'rule out old',sum(b),'first compulsory hit',m-3)
    print('Counts use independent include/omit choices. No sampling probability is assumed.')
if __name__=='__main__':validate()
