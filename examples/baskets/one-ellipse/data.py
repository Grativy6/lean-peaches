"""Rebuild a single rational ellipse and verify every point on the two clocks."""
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
I=sorted(set(range(0,49,4))|set(range(0,49,3)))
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
def pt(j,B,con=ELL,anchor=ANCHOR):
    A,C,L=anchor; a,b,c,d,e,f=con
    g=(2*a*A+b*C+d*L)*B+(b*A+2*c*C+e*L)*j
    h=a*B*B+b*B*j+c*j*j
    X,Y,T=A*h-B*g,C*h-j*g,L*h
    z=gcd(X,Y,T)*(1 if T>0 else -1)
    return X//z,Y//z,T//z
def found(i,D=10**16):
    x0,y0,t0=ANCHOR
    (x,u),(y,v)=region(i)
    def contains(X,Y,K):
        return x*K<X*S<u*K and y*K<Y*S<v*K
    if contains(*ANCHOR):return ANCHOR,0
    r=0
    l=2**16
    while l-r>1:
        m=(l+r)//2
        X=x*65536+(u-x)*m;Y=v*65536-(v-y)*m
        if raw(ELL,X,Y,S*65536)<0:r=m
        else:l=m
    m=R(l+r,2)
    X=x*65536+(u-x)*m;Y=v*65536-(v-y)*m
    K=round(D*(Y-y0*65536)/(X-x0*65536))
    for j in [K,K+1,K-1]:
        p=pt(j,D)
        if contains(*p) and raw(ELL,*p)==0:return p,j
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
def packet(i):
    ref=joint(R(i,48))
    (x,y,z),j=found(i)
    return rational(*ref),(x,y,z),j
def pairs(p):return R(p[0],p[2]),R(p[1],p[2])
def matches(a,b,d):
    g=10**d;mid=[round(v*g) for v in pairs(a)]
    return all(2*abs(v*g-u)<1 for p in [a,b] for v,u in zip(pairs(p),mid))
def dataset():
    rows=[]
    for i in I:
        a,b,j=packet(i)
        rows.append(dict(t=i,blue=list(map(str,a)),gold=list(map(str,b)),slope=str(j)))
    return dict(rows=rows,hyperbola=list(map(str,HYP)),ellipse=list(map(str,ELL)))
def clock_test(i):
    v=R(i*498,48*497)
    return rational(*joint(v))
def validate():
    require(factors(ELL)[0]<0<factors(HYP)[0] and all(factors(c)[1] for c in [ELL,HYP]),'type')
    require(len(I)==25 and [len([i for i in I if i%h==0]) for h in [4,3]]==[13,17],'clocks')
    print('Coefficients in order x², xy, y², x, y, 1')
    print('Hyperbola',*HYP)
    print('Ellipse',*ELL)
    print('Discriminant and four times homogeneous determinant')
    print('H',*factors(HYP));print('E',*factors(ELL))
    print('Both conics use the same original axes.')
    D=dataset()
    require(D==json.loads((ROOT/'examples/points.json').read_text()),'experiment drift')
    for lang,ext in [('lean','lean'),('rocq','v')]:
        src=(ROOT/lang/('TwoDials.'+ext)).read_text()
        from_src=lambda name:re.search(r'(?:def|Definition) '+name+r' .*?:=\n([^\n]+(?:\n   .*?)*)\n\n',src).group(1).rstrip('.')
        for name,h in [('thirteen',4),('seventeen',3),('pooled',1)]:
            require(list(map(int,re.findall('tickT (\\d+)',from_src(name))))==[i for i in I if i%h==0],name)
        require([int(from_src('oval'+letter))for letter in 'ABCDEF']==ELL,'conic '+lang)
        require([int(from_src(v)) for v in ['baseX','baseY','stride']]==[ANCHOR[0],ANCHOR[1],10**16],'parameters')
        js={int(i):int(j) for i,j in re.findall(r'chooseZ \(eqB i (\d+)\) (\d+)',from_src('slope'))}
        require(len(js)==24 and all(js.get(r['t'],0)==int(r['slope']) for r in D['rows']),'secants')
    print('PASS reconstructed both source tables and all secant choices')
    rows=[packet(i) for i in I]
    for a,b,_ in rows:
        require(a[2]>0 and b[2]>0 and raw(HYP,*a)==raw(ELL,*b)==0,'incidence')
        require(all(matches(a,b,d) for d in range(12)),'interior')
    for h in [4,3,1]:
        sub=[row for row,i in zip(rows,I) if i%h==0]
        for col,expected in [(0,list(HYP)),(1,[-v for v in ELL])]:
            require(coefficients([pairs(r[col]) for r in sub])==expected,'row reduction')
        print('PASS',len(sub),'rows, exact ranks 5 and 5, same two conics')
    for d in [9,10,11,12]:
        print('digits',d,'point pairs sharing a box',sum(matches(a,b,d) for a,b,j in rows))
    require(all(not matches(a,b,12) for a,b,_ in rows),'twelve')
    early=[clock_test(i) for i in I]
    require(all(raw(HYP,*a)==0 for a in early),'changed clock on arc extension')
    print('Control with 498 in place of 497. Both incidence tests still pass.')
    print('At eleven places',sum(matches(z,b,11) for z,(_,b,j) in zip(early,rows)),'of the 25 point pairs still share a box.')
    print('PASS 25 rational pairs in strict shared cells for all twelve precisions 0..11.')
    print('The independent point test at twelve only excludes these fits. The formal quarter-point proof excludes every ellipse.')

if __name__=='__main__':validate()
