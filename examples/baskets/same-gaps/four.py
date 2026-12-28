"""Exact four-gap oracle and independent checkable contacts. Width is the full side in grid units."""
from fractions import Fraction as Q
from itertools import combinations,permutations
from pathlib import Path
from math import gcd
from functools import lru_cache
import csv,hashlib,json,re,sys
here=Path(__file__).resolve().parent
desk=here.parent
csvfile=desk/'sunflower-gaps/examples/70-32.csv'
def need(c,t):
    if not c:raise ValueError(t)
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def field():
    with csvfile.open(newline='',encoding='utf8')as f:
        rows=list(csv.reader(f))
    need(rows[0]==['x','y','left','right']and len(rows)==63,'field')
    data=[tuple(map(int,r[:2]))for r in rows[1:]]
    need(len(set(data))==62,'unique centers')
    return data
P=field()
def minus(a,b):return a[0]-b[0],a[1]-b[1]
def plus(a,b):return a[0]+b[0],a[1]+b[1]
def scale(k,a):return k*a[0],k*a[1]
def dot(a,b):return a[0]*b[0]+a[1]*b[1]
def det(a,b,c):return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
def span(a,b):return abs(b[0]-a[0])+abs(b[1]-a[1])
def normal(a,b):return a[1]-b[1],b[0]-a[0]
def sign(v):return 1 if v>0 else -1
def price(xs):
    # The signed minors sum to zero. A lone sign identifies a strictly interior center.
    a,b,c,d=xs
    values=(-det(b,c,d),det(a,c,d),-det(a,b,d),det(a,b,c))
    if 0 in values:return 4,0,1
    n=sum(v>0 for v in values)
    if n==2:return (5 if len(set(map(abs,values)))==1 else 4),0,1
    p=next(k for k,x in enumerate(values)if (x>0)==(n==1))
    first=True
    for i in range(4):
        if i==p:continue
        j,k=(t for t in range(4)if t!=p and t!=i)
        num,den=abs(values[i]),span(xs[j],xs[k])
        if first or num*y<x*den:x,y,first=num,den,False
    g=gcd(x,y)
    return p,x//g,y//g
def possible(key,w):
    k,a,b=key
    return w>0 if k==5 else a<=w*b
def score4(xs):
    # The executable theorem's exhaustive ordered obstruction spelling, for direct controls.
    edges=[]
    for a,b,c,p in permutations(xs):
        if det(a,b,c)>0 and plus(a,c)==plus(b,p):return 5,Q(0)
        if min(det(a,b,p),det(b,c,p),det(c,a,p))>0:
            edges.append((xs.index(p),min(Q(det(x,y,p),span(x,y))for x,y in [(a,b),(b,c),(c,a)])))
    return edges[0]if edges else (4,Q(0))

def extends(o,end,z):
    return det(o,end,z)==0 and all(min(x,y)<=v<=max(x,y)for x,y,v in zip(o,end,z,strict=True))
def clip(u):
    return [[str(Q(x)),str(Q(y))]for x,y in u]
def cover(xs,w,key):
    # Return the two arm tips, then the joint, then one contact for each input, in input order.
    need(possible(key,w),'unaffordable')
    def check(ends,o,contacts):
        a,b=ends
        if a==o:a=plus(o,(1,0))
        if b==o:b=plus(o,(0,1))
        for x,z in zip(xs,contacts,strict=True):
            need(all(2*abs(y)<=w for y in minus(x,z)),'outside square')
            need(extends(o,a,z)or extends(o,b,z),'not on a segment')
        return dict(joint=clip([o])[0],tips=clip([a,b]),contacts=clip(contacts))
    if key[0]==5:
        i,j,k,l=next(t for t in permutations(range(4))
            if plus(xs[t[0]],xs[t[2]])==plus(xs[t[1]],xs[t[3]]))
        a,b,c,p=[xs[s]for s in (i,j,k,l)]
        h=1+2*span(a,p)/Q(w)
        o=plus(p,scale(h-1,minus(p,c)))
        v=list(xs);v[i]=plus(a,scale(1/h,minus(p,a)))
        return check((b,c),o,v)
    if key[0]<4:
        l=key[0];p=xs[l]
        for i,j in combinations([u for u in range(4)if u!=l],2):
            a,b=xs[i],xs[j];z=det(a,b,p)
            if abs(z)*key[2]!=key[1]*span(a,b):continue
            u,v=normal(a,b)
            shift=scale(Q(z,2*span(a,b)),(sign(u),sign(v)))
            row=list(xs)
            row[i]=plus(a,shift);row[j]=plus(b,shift);row[l]=minus(p,shift)
            ends=sorted((row[i],row[j],row[l]))
            return check((ends[2],row[6-i-j-l]),ends[0],row)
        raise ValueError('missing critical edge')
    for i,j,k in combinations(range(4),3):
        if not det(xs[i],xs[j],xs[k]):
            ends=sorted((xs[i],xs[j],xs[k]))
            return check((ends[2],xs[6-i-j-k]),ends[0],xs)
    for a,b,c,p in permutations(xs):
        f=det(a,b,c);g=det(a,b,p)
        if f>g>0 and min(det(c,p,a),det(c,p,b))>0:
            o=scale(Q(1,f-g),minus(scale(f,p),scale(g,c)))
            return check((b,c),o,xs)
    raise ValueError('no support pair')

def single(xs):
    candidates={(1,0),(0,1)}|{normal(p,q)for p,q in combinations(xs,2)if p!=q}
    def inspect(n):
        levels=[dot(n,p)for p in xs]
        return Q(max(levels)-min(levels),sum(map(abs,n))),n,min(levels)+max(levels)
    return min(map(inspect,candidates))
def report(xs,width):
    need(type(width)is Q and 0<=width<=5000,'width')
    need(len(xs)==4 and all(len(r)==2 and all(type(z)is int and abs(z)<=10000 for z in r)for r in xs),'coordinates')
    key=price(xs)
    need(score4(list(xs))==(key[0],Q(*key[1:])),'ordered test disagrees')
    line,n,twice=single(xs)
    ok=possible(key,width)
    return dict(format='joined-arms/1',centers=xs,side=str(width),
        oneLine=dict(minimum=str(line),normal=n,doubleOffset=twice,fits=width>=line),
        oneBend=dict(inner=key[0]if key[0]<4 else None,infimum=str(Q(*key[1:])),
                     attained=key[0]!=5,fits=ok,
                     witness=cover(xs,width,key)if ok else None),
        twoIndependent=True)
def select(text):
    parts=text.split(',')
    need(len(parts)==4 and all(re.fullmatch('0|[1-9][0-9]?',s) and int(s)<62 for s in parts),'four zero-based row IDs needed')
    return [P[int(x)]for x in parts]
def chosen(what):
    return [(0,0),(5,0),(5,5),(0,5)]if what=='square'else select(what)
if __name__=='__main__':
    import argparse
    sys.path.insert(0,str(desk/'the-lost-slip'))
    from lostmail import compare_report
    p=argparse.ArgumentParser()
    p.add_argument('rows');p.add_argument('width');p.add_argument('--compare',type=Path)
    a=p.parse_args()
    try:
        need(re.fullmatch(r'[0-9]{1,9}(/[1-9][0-9]{0,8})?',a.width),'enter full side as a nonnegative integer or fraction')
        doc=report(chosen(a.rows),Q(a.width))
        if a.compare:compare_report(a.compare,doc)
    except (ZeroDivisionError,OSError,ValueError,RecursionError)as e:
        print(json.dumps(dict(error=str(e))))
        sys.exit(2)
    print(json.dumps(doc,indent=2))
    sys.exit(0 if doc['oneBend']['fits']else 1)
