"""Sweep the grid by exact rational enclosures of the crossing times."""
from math import isqrt
from fractions import Fraction as R
import json,hashlib
from kernel import ROOT,require
H=(290,-1623,-245,-198825,274110,-131857839)
E=(-217965913270000,-2625740000000000,-36910000000000000,7903944368324118600,-23137869563400000000,-8435200618331819340687)
G=2000000
X0,X1=1688076732,1690286444
Y0,Y1=-173241302,-172337454
def root(c,y,S=10**12):
 a,b,h,d,e,f=c
 B=b*y+d*G;C=(h*y+e*G)*y+f*G*G
 w=(-B*S+isqrt((B*B-4*a*C)*S*S))//(2*a)
 return w-((a*w+B*S)*w+C*S*S>0)

T=10**21
X=(1117906717836720,938082390840,220085019)
Y=(-114726784278288,652213807728,-119305347)
D=(1324473818080,-620267928,-988036)
def time(poly,i):
    # At t on the increasing arc the derivative at the root is positive.
    c=G*poly[0]-i*D[0];b=G*poly[1]-i*D[1];a=G*poly[2]-i*D[2]
    p=(-b*T+isqrt((b*b-4*a*c)*T*T))//(2*a)
    p-=((a*p+b*T)*p+c*T*T>0)
    if not (a*p+b*T)*p+c*T*T<=0<(a*(p+1)+b*T)*(p+1)+c*T*T:raise ValueError(i)
    return p

def digit(i):
    for j in range(6,-1,-1):
        if i%2:return j
        if i%10:break
        i//=10
    return 7 # extra lattice line
def scan():
    i=X0+1;j=Y0+1
    a=time(X,i);b=time(Y,j)
    digits=[[0,0]for i in range(8)]
    seq=bytearray();line=None;prev=0;shortest=None
    while i<=X1 or j<=Y1:
        if a<b:
            stamp,k,axis=a,i,0
            i+=1
            a=time(X,i) if i<=X1 else T+2
        elif b<a:
            stamp,k,axis=b,j,1
            j+=1
            b=time(Y,j) if j<=Y1 else T+2
        else:raise ArithmeticError('unordered')
        if stamp<=prev+1:raise ArithmeticError('overlapping bracket')
        if line and (shortest is None or stamp-prev<shortest[0]):
            shortest=(stamp-prev,len(seq),line,(axis,k))
        digits[digit(k)][axis]+=1
        seq.append(axis);line=(axis,k);prev=stamp
    require(prev<T and len(seq)==3113560,'count')
    return digits,seq,shortest

def uv(t):
    def g(poly):return poly[0]+poly[1]*t+poly[2]*t*t
    return G*g(X)/g(D),G*g(Y)/g(D)

def velocities():
    # For each horizontal wall compare its two nearest vertical wall visits.
    S=10**12
    small={0:None,1:None};large=small.copy()
    for j in range(Y0+1,Y1+1):
        h=root(H,j,S);e=root(E,j,S);i=h//S
        if i!=e//S:raise ArithmeticError('different ordering')
        for vertex in (i,i+1):
            if not X0<vertex<=X1:continue
            a,b=abs(h-vertex*S),abs(e-vertex*S)
            if min(a,b)<=1:raise ArithmeticError('cannot isolate')
            for key in ([0,1] if j%2 and vertex%2 else [0]):
                z=(b/a,vertex,j,a,b)
                if small[key] is None or z<small[key]:small[key]=z
                if large[key] is None or z>large[key]:large[key]=z
    return [small[1],large[1],small[0],large[0]]

def frame(i,j):
    # Mark the two wall events around one close approach to a grid corner.
    # All coordinate offsets below are in lattice units, relative to (i,j).
    s=time(X,i);t=time(Y,j)
    x0,y0=uv(R(2*s+1,2*T));x1,y1=uv(R(2*t+1,2*T))
    require(abs(x0-i)<R(1,10**12) and abs(y1-j)<R(1,10**12),'time inversion')
    def fy(y):
        a,b,c,d,e,f=E
        return a*i*i + b*i*y + c*y*y + d*i*G + e*y*G + f*G*G
    l,r=R(j-1),R(j+1)
    require(fy(l)>0>fy(r),'ellipse')
    for _ in range(80):
        z=(l+r)/2
        if fy(z)>0:l=z
        else:r=z
    res=[]
    for c in [H,E]:
        p=root(c,j,T)
        a,b,h,d,e,f=c
        w=lambda q: a*q*q+(b*j+d*G)*q*T+((h*j+e*G)*j+f*G*G)*T*T
        require(w(p)<=0<w(p+1),'exact x bracket')
        res.append(R(2*p+1,2*T)-i)
    require(abs(res[0]-(x1-i))<R(1,10**12),'original')
    require(all(abs(a)<1 for a in [res[0],res[1],y0-j,l-j,r-j]),'adjacent')
    return dict(i=i,j=j,xFirst=s<t,tx=str(s),ty=str(t),dt=str(abs(t-s)),
        # Numerical values for the screen only. Mark the signed displacements.
        vertical=[float(y0-j),float((l+r)/2-j)],horizontal=[float(t)for t in res],
        ratio=float(res[1]/res[0]),digitX=digit(i),digitY=digit(j))

def controls():
    pairs=[(1688687143,-172991431),(1688552821,-173046403),
           (1689477549,-172668097),(1688103492,-173230345),(1689884823,-172501588)]
    return [frame(i,j) for i,j in pairs]

def validate():
    start,end=uv(R(0)),uv(R(1))
    require([int(v//1)for v in (*start,*end)]==[X0,Y0,X1,Y1],'endpoint floors')
    digits,seq,gap=scan()
    print('PASS exact time brackets of width 10^-21 of the clearance sweep in strictly increasing order.')
    for d,(nx,ny) in enumerate(digits):
        print('Auxiliary only' if d==7 else f'Places {d}',nx,ny,nx+ny)
    print('Trigger order SHA256, byte 0 for X and 1 for Y',hashlib.sha256(seq).hexdigest())
    print('Distinct transitions in the seven combined prints',sum(a+b for a,b in digits[:7]))
    print('All lattice events',len(seq))
    print('Shortest successive start-index difference at bracket scale',gap)
    require(gap==(286550438,1974021,(0,1689477549),(1,-172668097)),'gap')
    cases=controls()
    require(json.loads((ROOT/'examples/motion.json').read_text())==dict(places=digits,cases=cases),'study file')
    picks=velocities()
    require([(x,y)for _,x,y,_,_ in picks]==[(c['i'],c['j']) for c in [cases[0],cases[1],cases[3],cases[4]]],'examples')
    for p in cases:
        print('Example',p['i'],p['j'],'X time index',p['tx'],'Y time index',p['ty'],
            'ratio of horizontal distances',format(p['ratio'],'.10f'))
    print('The event bijection and the continuous motion are formal. Interval timing estimates and the illustrative ratios are separate calculations.')
if __name__=='__main__':validate()
