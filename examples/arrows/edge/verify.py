"""Certificate for a common center and one edge length. Python 3.11+, no packages.
Coordinates are tuples of coefficients of 1, sqrt(5), sqrt(2), sqrt(10).
Arrow numerators use denominator 2; centered vertex numerators use 4.
"""
from itertools import combinations, product
from pathlib import Path
from collections import Counter,defaultdict
import json,sys

HERE=Path(__file__).resolve().parent
O=(0,0,0,0)
def sc(a=0,b=0,c=0,d=0):return (a,b,c,d)
def add(a,b):return tuple(x+y for x,y in zip(a,b,strict=True))
def neg(a):return tuple(-x for x in a)
def sub(a,b):return add(a,neg(b))
def mul(x,y):
    a,b,c,d=x;e,f,g,h=y
    return (a*e+5*b*f+2*c*g+10*d*h,a*f+b*e+2*(c*h+d*g),
            a*g+c*e+5*(b*h+d*f),a*h+b*g+c*f+d*e)
def sign5(x):
    a,b=x
    if b==0:return (a>0)-(a<0)
    if b<0:return -sign5((-a,-b))
    return 1 if a>=0 or 5*b*b>a*a else -1
def sign(x):
    a,b,c,d=x
    u=sign5((a,b));v=sign5((c,d))
    if u==0 or v==0 or u==v:return u or v
    r=sign5((a*a+5*b*b-2*c*c-10*d*d,2*a*b-4*c*d))
    return u*r

Z=(O,O,O)
def plus(a,b):return tuple(map(add,a,b))
def flip(a):return tuple(map(neg,a))
def minus(a,b):return plus(a,flip(b))
def dot(a,b):
    v=O
    for x,y in zip(a,b):v=add(v,mul(x,y))
    return v
def cross(a,b):
    return tuple(sub(mul(a[i],b[j]),mul(b[i],a[j])) for i,j in [(1,2),(2,0),(0,1)])
def d2(a,b):v=minus(a,b);return dot(v,v)
def v(*args):return tuple(sc(a) if type(a)==int else a for a in args)

R=sc(0,1)
N=neg(R)
arrows=[
  v(0,N,-1),v(0,N,1),v(N,0,-1),v(0,1,R),v(-1,2,-1),
  v(1,0,N),v(N,1,0),v(1,1,-2),v(1,1,2),v(1,2,-1),v(1,2,1),
  v(sc(-1,0,1),sc(1,0,1),0),v(sc(1,0,1),sc(-1,0,1),0)]
def targets():
    def signs(t):
        return set(tuple(x if y else neg(x) for x,y in zip(t,s)) for s in product((0,1),repeat=3))
    def cycle(t):
        return set.union(*(signs(t[i:]+t[:i]) for i in range(3)))
    p=sc(2,2)
    t={v(sc(2,0,n),sc(-2,0,n),0) for n in (-2,2)}|{v(-2,2,4),v(-2,2,-4)}
    octa={v(4,-4,0),v(-4,4,0)}|{v(sc(0,0,n),sc(0,0,n),k) for n,k in product((-2,2),(-4,4))}
    return {'tetrahedron':t,'cube':signs(v(4,4,4)),'octahedron':octa,
            'icosahedron':cycle(v(0,4,p)),
            'dodecahedron':signs((p,p,p))|cycle(v(0,4,sc(6,2)))}

def words():
    # A set bit includes the chair. Sign sums subtract half the total automatically.
    y=defaultdict(list)
    half_sum=Z
    for a in arrows:half_sum=plus(half_sum,a)
    for i in range(1,1<<len(arrows)):
        b=Z
        for j,a in enumerate(arrows):
            if i>>j&1:b=plus(b,a)
        y[minus(plus(b,b),half_sum)].append(i)
    return y,half_sum

def planes(x):
    families=set()
    for i,j,k in combinations(range(len(x)),3):
        a=x[i]
        normal=cross(minus(x[j],a),minus(x[k],a))
        assert normal!=Z
        sides=[sign(dot(normal,minus(b,a))) for b in x]
        assert any(sides)
        if -1 not in sides or 1 not in sides:
            families.add(tuple(l for l,t in enumerate(sides) if not t))
    return sorted(families)

# vertices, edges, faces, degree, sides, expected squared radius in numerator units
spec={'tetrahedron':(4,6,4,3,3,sc(24)), 'cube':(8,12,6,3,4,sc(48)),
      'octahedron':(6,12,8,4,3,sc(32)), 'icosahedron':(12,30,20,5,3,sc(40,8)),
      'dodecahedron':(20,30,12,3,5,sc(72,24))}

def check(examples=None,known=None,report=print):
    assert len(arrows)==13 and all(dot(x,x)==sc(6) for x in arrows)
    y,m=words() if known is None else known
    out={}
    occupied=set()
    for name,items in (targets() if examples is None else examples).items():
        n,e,f,q,s,r=spec[name]
        assert len(items)==n and occupied.isdisjoint(items)
        occupied.update(items)
        x=sorted(items)
        assert all(dot(t,t)==r for t in x)
        assert tuple(tuple(map(sum,zip(*row)))for row in zip(*x))==Z
        assert all(t in y for t in x)
        edges=set()
        for i,j in combinations(range(n),2):
            gap=sign(sub(d2(x[i],x[j]),sc(64)))
            assert gap>=0
            if gap==0:edges.add((i,j))
        assert len(edges)==e
        faces=planes(x)
        assert len(faces)==f and n-e+f==2
        ordered=[]
        for face in faces:
            assert len(face)==s
            cycle=[face[0]]
            while len(cycle)<s:
                cycle.append(min(j for j in face if j not in cycle and tuple(sorted((j,cycle[-1]))) in edges))
            for i,j in combinations(face,2):
                gap=abs(cycle.index(i)-cycle.index(j))
                assert d2(x[i],x[j])==(sc(64) if gap in (1,s-1) else sc(128) if s==4 else sc(96,32))
            ordered.append(cycle)
        assert all(sum(i in t for t in edges)==q==sum(i in t for t in faces)for i in range(n))
        assert all(sum(i in t and j in t for t in faces)==2 for i,j in edges)
        report(name,'V E F',n,e,f,'squared radius × 16',r,'all squared edges × 16 = 64')
        out[name]=dict(points=x,groups=[sorted(y[t],key=lambda m:(m.bit_count(),m)) for t in x],edges=sorted(edges),faces=ordered)
    report(len(occupied),'distinct corners,',sum(len(g['edges']) for g in out.values()),'edges. Four times center:',m)
    return dict(arrows=arrows,center=m,shapes=out)

if __name__=='__main__':
    if not __debug__: raise RuntimeError('Run without -O')
    data=check()
    text=json.dumps(data,separators=(',',':'))+'\n'
    if '--save' in sys.argv:
        with (HERE/'certificate.json').open('x',encoding='utf-8',newline='\n') as f:f.write(text)
    assert (HERE/'certificate.json').read_bytes()==text.encode()
