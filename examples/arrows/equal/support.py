"""Common support in rank-six models. Count candidates by their exact Gram tests.
One free column t, either extra or splitting a column h into t and h-t."""
from math import isqrt
from fractions import Fraction as Q
from models import *
from fixed import linear_sums

def square(r):
    return r>=0 and isqrt(r.numerator)**2==r.numerator and isqrt(r.denominator)**2==r.denominator

def maybe_square(value,den):
    # If alpha^2 = x+y phi then Tr(alpha)^2 and
    # (alpha-alpha')^2 / 5 are rational squares. N(alpha)^2=N(value/den).
    x,y=map(lambda v:Q(v,den),value)
    n=x*x+x*y-y*y
    if not square(n):return False
    root=Q(isqrt(n.numerator),isqrt(n.denominator))
    return any(square(2*x+y+2*t) and square((2*x+y-2*t)/5) for t in (root,-root))

def may_ico(m):
    # For six independent arrows, an icosahedron needs all six coordinates.
    # Its six antipodal axes have squared cosine 1/5 pairwise.
    rays=linear_sums(m,(1,-1))[:32]
    for a in rays:
        r=length(a)
        if sum(length(b)==r and k(5,mul(dot(a,b),dot(a,b)))==mul(r,r) for b in rays)>=5:
            return True
    return False

def cross(a,b):
    A=list(zip(a[:3],a[3:]))
    B=list(zip(b[:3],b[3:]))
    cols=[diff(mul(A[i],B[j]),mul(A[j],B[i])) for i,j in [(1,2),(2,0),(0,1)]]
    return tuple(x for row in zip(*cols) for x in row)

def test(tri,coef,h,L,has_ico,stats):
    # The first direction uses t. Tested directions are p+a*t, q+b*t, r+c*t.
    p,q,r=tri
    a,b,c=coef
    stats['triples']+=1
    U=diff(k(a,q),k(b,p))
    V0=diff(k(a,r),k(c,p))
    R=length(U)
    s=a*a+b*b
    if R==O or k(s,length(V0))!=k(a*a+c*c,R) or k(s,dot(U,V0))!=k(b*c,R):
        return
    stats['shape']+=1
    n=cross(U,V0)
    d=s+c*c
    y=add(add(k(a,p),k(b,q)),k(c,r))
    # y+d*t = +/- n/(a*sqrt(R/s)). Eliminate the sign by squaring.
    C=add(k(s,length(y)),diff(k(d,R),k(s*d*d,L)))
    v=dot(n,y)
    if k(a*a,mul(R,mul(C,C)))!=k(4*s*s*s,mul(v,v)):return
    stats['length']+=1
    if h!=V:
        z=add(k(2,dot(y,h)),k(d,length(h)))
        f=dot(n,h)
        if k(a*a,mul(R,mul(z,z)))!=k(4*s,mul(f,f)):return
    stats['split']+=1
    assert not maybe_square(R,s),(tri,coef,R,s,'radius square')
    # An orthogonal triple over K forces its radius to belong to K by determinant.
    # Hence t lies outside K^3. An icosahedron must then descend to the six columns.
    assert not has_ico,(tri,coef,'check icosahedron')
    stats['excluded']+=1

def check(marked,m):
    stats=Counter()
    fixed,h=(m[:-1],m[-1]) if marked else (m,V)
    L=length(m[0])
    has_ico=may_ico(m)
    for size in range(len(fixed)+1):
        for sub in combinations(fixed,size):
            p=linear_sums(sub,(1,-1))
            for tri in combinations(p,3):
                test(tri,(1,1,1),h,L,has_ico,stats)
            if marked:
                plus=[add(x,h) for x in p]
                minus=[diff(x,h) for x in p]
                for j in (1,2,3):
                    coef=(2,)*j+(0,)*(3-j)
                    for active in combinations(minus,j):
                        for other in combinations(plus,3-j):
                            test(active+other,coef,h,L,has_ico,stats)
    assert stats['split']==stats['excluded']
    return has_ico,stats

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Use Python without -O')
    total=Counter()
    for i,(marked,m,n) in enumerate(families()):
        ico,results=check(marked,m)
        print(i,'split' if marked else 'extra','multiplicity',n,'ico filter',ico,dict(results),flush=True)
        total.update(results)
    print('All common-support cases:',dict(total))
