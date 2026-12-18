"""Exact finite part of the lower bounds. Run with Python 3.11+, no packages.
Read the normalization argument in README.md before interpreting this check.
Pairs of integers denote a+b*phi. All cross products of directions here are
tested by dot products. A common nonzero denominator is harmless.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import product, combinations
from pathlib import Path
import json
import argparse

HERE = Path(__file__).resolve().parent
SIGNS = (1,-1)
ZERO = (0,0)
E = tuple(tuple(int(i==j) for i in range(3)) for j in range(3))


def neg(v):
    return tuple(-a for a in v)


def plus(p,q):
    return tuple(x+y for x,y in zip(p,q,strict=True))


def rot(v,j):
    return v[-j:]+v[:-j]


def normalized_D():
    # Three coefficients of 1 followed by three coefficients of phi.
    p = [s+(0,0,0) for s in product(SIGNS,repeat=3)]
    p += [rot((0,-a,0),j)+rot((0,a,b),j)
          for j in range(3) for a,b in product(SIGNS,repeat=2)]
    return p


def eval_row(f,x):
    return sum(a*b for a,b in zip(f,x,strict=True))


def rows():
    # Cube corners force x = ±e_i. Normalize its sign to +.
    # Each y_i occurs on a phi coordinate of one other rectangle,
    # so it must be -1, 0 or 1. No real-valued search bound is assumed.
    d=normalized_D()
    good=[e+y for e in E for y in product((-1,0,1),repeat=3)
          if all(abs(eval_row(e+y,p))==1 for p in d)]
    assert len(good)==12
    return good


def scaled_inverse(matrix):
    # Gauss-Jordan over the rationals. Returns 4 times the inverse.
    m=[[Q(a) for a in row]+[Q(int(i==j)) for j in range(6)]
       for i,row in enumerate(matrix)]
    for i in range(6):
        k=next((k for k in range(i,6) if m[k][i]),None)
        if k is None:
            return None
        m[i],m[k]=m[k],m[i]
        m[i]=[v/m[i][i] for v in m[i]]
        for k in range(6):
            if k!=i and m[k][i]:
                m[k]=[x-m[k][i]*y for x,y in zip(m[k],m[i])]
    inv=tuple(tuple(int(4*x) for x in row[6:]) for row in m)
    # Direct integer check also verifies that scaling never truncated.
    assert all(eval_row(row,col)==4*int(i==j) for i,row in enumerate(matrix)
               for j,col in enumerate(zip(*inv)))
    return inv


def dot(u,v):
    a,b,c,d,e,f=u
    x,y,z,r,s,t=v
    g=d*r+e*s+f*t
    return (a*x+b*y+c*z+g, a*r+b*s+c*t+d*x+e*y+f*z+g)


def directions(cols,mask,widen=False):
    # Generate each direction only once up to overall sign.
    choices=[(1,-1) if mask>>j&1 else ((0,2,-2) if widen else (0,))
             for j in range(6)]
    for signs in product(*choices):
        if next((x for x in signs if x),0)<=0: continue
        yield tuple(eval_row(row,signs) for row in zip(*cols)),signs


def examine(cols,mask,widen=False):
    # If two opposite pairs can be axes of one regular octahedron they
    # have the same length and their dot product is zero. Three axes form
    # a triangle in this graph. Discard parallel copies only up to sign.
    shells=defaultdict(list)
    for v,s in directions(cols,mask,widen):
        assert dot(v,v)!=ZERO
        shells[dot(v,v)].append((v,s))
    tests=pairs=triangles=left=max_degree=0
    examples=[]
    for radius,items in shells.items():
        adj=[set() for _ in items]
        left+=len(items)
        for i,(a,sa) in enumerate(items):
            for j in range(i):
                b,sb=items[j]
                tests+=1
                if dot(a,b)!=ZERO:continue
                pairs+=1
                for k in sorted(adj[i]&adj[j]):
                    triangles+=1
                    examples.append((sa,sb,items[k][1]))
                adj[i].add(j)
                adj[j].add(i)
        max_degree=max(max_degree,max(map(len,adj)))
    return (left,tests,pairs,triangles,max_degree),examples


def signature(cols):
    # Distances from the center for the 64 signed sums, scaled uniformly
    # by 4 before squaring. Include both signs for the stated multiplicity.
    return tuple(sorted((a,b,2*m) for (a,b),m in
                  Counter(dot(v,v) for v,_ in directions(cols,63)).items()))


def six():
    forms=rows()
    counts=Counter()
    records=[]
    for ix in combinations(range(12),6):
        counts['choices']+=1
        inv=scaled_inverse([forms[i] for i in ix])
        if inv is None:
            counts['singular']+=1
            continue
        cols=tuple(zip(*inv))
        counts['invertible']+=1
        totals=[0,0,0,0,0]
        for mask in range(64):
            if mask.bit_count()<3:continue
            counts['supports']+=1
            result,bad=examine(cols,mask)
            assert not bad,(ix,mask,bad)
            for i in range(4): totals[i]+=result[i]
            totals[4]=max(totals[4],result[4])
        for i,field in enumerate(['rays','comparisons','pairs','triangles']):
            counts[field]+=totals[i]
        counts['max_degree']=max(counts['max_degree'],totals[4])
        records.append((ix,cols,signature(cols),totals))
    assert counts['choices']==924 and counts['invertible']==494
    assert counts['triangles']==0
    return forms,counts,records


def old():
    # The twelve original arrows are ± these six Q-independent vectors.
    # Any subcollection omitting an arrow has width at most 1 on its
    # axis. Thus it suffices to look for triples in the full box for
    # which some one coordinate can use a width-one interval.
    cols=tuple(rot((0,1,0),j)+rot((0,0,s),j) for j in range(3) for s in SIGNS)
    assert scaled_inverse(tuple(zip(*cols))) is not None
    locations=[]
    count=Counter()
    for odd in range(64):
        result,examples=examine(cols,odd,True)
        count['rays']+=result[0]
        count['comparisons']+=result[1]
        count['pairs']+=result[2]
        count['triangles']+=len(examples)
        for triple in examples:
            need=[max(map(abs,v)) for v in zip(*triple)]
            # Odd coordinates only need width 1. An even coordinate
            # requires width 2 as soon as a difference is nonzero.
            assert need==[2]*6,(odd,triple,need)
            locations.append(triple)
    assert locations
    return count,locations

def gram(cols):
    return tuple(tuple(dot(u,v) for v in cols) for u in cols)

def congruence(target,source):
    """Return a signed permutation of the source columns matching target."""
    a,b=gram(target),gram(source)
    def search(keys):
        i=len(keys)
        if i==6:return keys
        for j in range(6):
            if a[i][i]!=b[j][j] or any(k==j for k,_ in keys):continue
            for s in SIGNS if i else (1,):
                if all(a[i][h]==(b[j][k] if s==t else neg(b[j][k])) for h,(k,t) in enumerate(keys)):
                    r=search(keys+[(j,s)])
                    if r:return r
        return None
    return search([])

def verify():
    forms,count,cases=six()
    types={}
    for ix,cols,s,total in cases:
        bucket=types.setdefault(s,dict(ids=ix,cols=cols,number=0))
        match=congruence(cols,bucket['cols'])
        assert match is not None
        assert sorted(i for i,_ in match)==list(range(6))
        assert gram(cols)==gram([tuple(k*x for x in bucket['cols'][j]) for j,k in match])
        bucket['number']+=1
    assert len(types)==17
    drops,frames=old()
    return dict(rows=forms,full=dict(count),frequencies=sorted(v['number'] for v in types.values()),
                classes=[dict(identifier=v['ids'],multiplicity=v['number'],squared_radii=s)
                    for s,v in types.items()],old=dict(drops),old_frames=frames)


if __name__=="__main__":
    if not __debug__:raise RuntimeError("Run without -O")
    cli=argparse.ArgumentParser()
    cli.add_argument("--save",action="store_true")
    args=cli.parse_args()
    result=verify()
    record=HERE/'result.json'
    if args.save:
        with record.open('x',encoding='utf-8',newline='\n') as f:
            json.dump(result,f,separators=(',',':'))
            f.write('\n')
    assert json.loads(record.read_bytes())==json.loads(json.dumps(result))
    print('Six arbitrary arrows',result['full'])
    print('Distinct signed-permutation types',len(result['classes']),result['frequencies'])
    print('Original twelve',result['old'])
    print('Every orthogonal frame with common midpoint in the box needs width two on all six axes.')
