"""Check every finite equal-arrow candidate without assuming unique labels.
Any three opposite pairs of a regular octahedron have the same midpoint,
the same length and three mutually perpendicular directions.
"""
from itertools import combinations,product
from collections import defaultdict
from pathlib import Path
import sys
from models import *

def linear_sums(fixed,options):
    out=[V]
    for a in fixed:
        out=[add(x,k(t,a)) for x in out for t in options]
    return out

def collisions(marked,m):
    """Every nontrivial coincidence of two endpoint-word sums determines t."""
    fixed,h=(m[:-1],m[-1]) if marked else (m,V)
    R=length(fixed[0])
    group=set()
    for x in linear_sums(fixed,range(-2,3)):
        for a in range(-2,3) if marked else (0,):
            # x + a*h + (b-a)*t = 0
            c=neg(add(x,k(a,h)))
            for b in range(a+1,3):
                den=b-a
                if length(c)!=k(den*den,R):continue
                if marked and k(2,dot(c,h))!=k(den,length(h)):continue
                base=tuple(k(den,p) for p in fixed)
                if marked:base+=(diff(k(den,h),c),)
                group.add(normalized(base+(c,)))
    return group

def octa(m):
    p=sorted(set(linear_sums(m,(0,1))))
    groups=defaultdict(list)
    for a,b in combinations(p,2):
        v=diff(a,b)
        groups[add(a,b),length(v)].append(v)
    for g in groups.values():
        if len(g)<3:continue
        for i,a in enumerate(g):
            ok=[b for b in g[i+1:] if dot(a,b)==O]
            if any(dot(b,c)==O for b,c in combinations(ok,2)):return True
    return False

def main(file):
    models=set()
    for line in Path(file).read_text().splitlines():
        den,*a=map(int,line.split())
        assert den and len(a)==42
        m=normalized([a[i:i+6] for i in range(0,len(a),6)])
        assert length(m[0])!=O and len(set(map(length,m)))==1
        models.add(m)
    assert len(models)==844
    print('Non-affine distinct sorted lists up to signs and common rational factor:',len(models))
    bases=families()
    finite=set().union(*(collisions(marked,m) for marked,m,_ in bases))
    print('Distinct fixed arrangements from sum relations:',len(finite))
    six={normalized(m) for flag,m,t in bases}
    print('Six-column controls:',len(six))
    tests=models|finite|six
    for m in sorted(tests):
        assert not octa(m),m
    print('All',len(tests),'finite candidates rejected by the midpoint and orthogonal axes test.')

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Use Python without -O')
    main(sys.argv[1])
