"""Enclose every pair of the previous nine arrows' subset sums.
All interval endpoints are integers in units of 10^-24.
"""
from collections import Counter
from itertools import combinations
from math import isqrt

S=10**24
def lit(a):return (a*S,a*S)
def plus(a,b):return a[0]+b[0],a[1]+b[1]
def minus(a,b):return a[0]-b[1],a[1]-b[0]
def times(a,b):
    q=[x*y for x in a for y in b]
    return min(q)//S,-(-max(q)//S)
def divide(a,d):
    assert d>0
    return a[0]//d,-(-a[1]//d)
def square(a):return times(a,a)
def root(a):
    assert a[0]>=0
    return (isqrt(a[0]*S),isqrt(a[1]*S)+1)
def norm(v):
    x,y,z=map(square,v)
    return plus(x,plus(y,z))
def arrows():
    O,I=lit(0),lit(1)
    f=divide(plus(I,root(lit(5))),2)
    p=minus(f,I);r=root(lit(2)); L=plus(f,lit(2))
    k=divide(minus(times(r,f),p),3)
    l=divide(minus(O,plus(f,times(r,p))),3)
    def split(a,b):
        h=root(minus(L,divide(plus(square(a),square(b)),4)))
        return [(x,divide(a,2),divide(b,2)) for x in (h,minus(O,h))]
    return (split(k,plus(p,l))+
        [(O,I,minus(O,f)),(f,O,I),(minus(O,f),O,I),(I,f,O),(I,minus(O,f),O)]
        +split(minus(I,k),minus(I,l))),f

def mark(interval,step=10**12):
    # Refuse to classify a value that could round to two different bins.
    lo,hi=[(x+step//2)//step for x in interval]
    assert lo==hi
    return lo

def intersect(a,b):return a[1]>=b[0] and b[1]>=a[0]
def run():
    A,f=arrows()
    pts=[(lit(0),)*3]
    for a in A:pts += [tuple(map(plus,x,a)) for x in pts]
    assert len(pts)==len({tuple(map(mark,x)) for x in pts})==512
    groups=Counter()
    for x,y in combinations(pts,2):
        groups[tuple(map(mark,map(plus,x,y))),mark(norm(tuple(map(minus,x,y))))]+=1
    print('Subset sums',len(pts),'unordered pairs',sum(groups.values()))
    found=0
    for (m,d),n in groups.items():
        if n<10:continue
        print('D candidate double center',m,'squared diameter',d,'pairs',n,'in 10^-12 units')
        def enclosure(t):return t*10**12-5*10**11,t*10**12+5*10**11
        diam=enclosure(d)
        # Regular squared diameters per squared edge: 3φ², φ+2 and 2.
        i=sum(ct for (c,z),ct in groups.items() if c==m and ct>=6 and
              intersect(times(plus(f,lit(2)),diam),times(times(lit(3),square(f)),enclosure(z))))
        o=sum(ct for (c,z),ct in groups.items() if c==m and ct>=3 and
              intersect(times(lit(2),diam),times(times(lit(3),square(f)),enclosure(z))))
        print('  eligible icosahedron pairs',i,'octahedron pairs',o)
        if i and o:found+=1
    assert not found
    print('No simultaneous D, I and O at a shared center and edge, even if the empty group is allowed.')

if __name__=="__main__":
    if not __debug__:raise RuntimeError('Run without -O')
    run()
