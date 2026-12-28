"""Question B69 through B73 with raw field and changed observations.
The Python reference builds sets from triples, then extends by feasibility."""
from itertools import combinations,permutations,product
from math import comb
from functools import lru_cache
from four import Q,det,span,dot,minus,normal,need,P
def row(points):return '\n'.join(f'{x},{y}'for x,y in points)
def mask(t):return sum(1<<k for k in t)
def section(s,t):
    k,y=0,1
    for a,b in s:
        if a>0:y=min(y,Q(t-b,a))
        elif a<0:k=max(k,Q(t-b,a))
        elif b>t:return False
        if k>y:return False
    return True
def slopes(p,sign):
    for x,y in permutations(p,2):
        i,j=minus(x,y)
        yield sign*i-j,j
def fits(p,w):return any(section(slopes(p,s),w)for s in (-1,1))
def trio(a,b,c):
    return abs(det(a,b,c)),max(span(a,b),span(b,c),span(c,a))
def triple(p,w):
    for t in combinations(range(len(p)),3):
        a,b=trio(*(p[i]for i in t))
        if a<=w*b:yield t
def cover_sets(p,w):
    n=len(p)
    if n<3:return [tuple(range(n))]
    # Every feasible larger collection has a feasible three-member prefix.
    work=list(triple(p,w))
    if not work:return list(combinations(range(n),2))
    seen=[]
    while work:
        ids=work.pop()
        seen.append(ids)
        for j in range(ids[-1]+1,n):
            if fits([p[i]for i in ids+(j,)],w):work.append(ids+(j,))
    return seen
def summarize(p,w):
    groups=cover_sets(p,w);best=max(map(len,groups))
    largest=[mask(g)for g in groups if len(g)==best]
    shared=(1<<len(p))-1
    for x in largest:shared&=x
    # Any pair fits the second line. Beyond that both lines need at least three.
    two=min(len(p),best+2)
    if best>=3:
        for x,y in combinations(map(mask,groups),2):two=max(two,(x|y).bit_count())
    return (best,len(largest),shared,two)
def level(p):
    # Minimize the upper envelope of all ordered projection differences on [0,1].
    def crossings(lines):
        yield Q(0);yield Q(1)
        for (m,c),(n,d)in combinations(lines,2):
            if m!=n:
                x=Q(d-c,m-n)
                if 0<x<1:yield x
    return min(max(m*x+c for m,c in lines)
        for s in (-1,1)for lines in [list(slopes(p,s))]for x in crossings(lines))
def strip(p):
    if len(p)==3:return Q(*trio(*p))
    ans=level(p[:4])
    # Filter every potential quartet by its four triangular lower bounds.
    if len(p)>=58 and all(x in p for x in (P[2],P[11],P[22],P[57])):
        ans=min(ans,level([P[i]for i in (2,11,22,57)]))
    if len(p)>=58:
        # Any actual group gives a valid upper bound. This one stays cheap after a translation.
        ans=min(ans,level([p[i]for i in (2,11,22,57)]))
    triangles=set(triple(p,ans))
    for t in sorted(triangles):
        for j in range(t[-1]+1,len(p)):
            if all((a,b,j)in triangles for a,b in combinations(t,2)):
                sample=[p[i]for i in t+(j,)]
                if fits(sample,ans):ans=min(ans,level(sample))
    return ans
def frame(p):
    groups=cover_sets(p,1)
    largest=max(map(len,groups))
    wins=[x for x in groups if len(x)==largest]
    out=[f'maximum {largest} {len(wins)}']
    if largest!=4 or len(wins)!=1:return out,None
    out.append(f'quartet {mask(wins[0])}')
    return out,wins[0]
def window(points,box):
    # All order changes for the projections of the 16 actual rectangle corners.
    rectangles=[[(2*x+i,2*y+j)for i,j in product((-1,1),repeat=2)]for x,y in points]
    rectangles.append(list(product(box[:2],box[2:])))
    corners=sum(rectangles,[])
    normals={(1,0),(0,1)}|{normal(a,b)for a,b in combinations(corners,2)if a!=b}
    for v in normals:
        intervals=[[dot(x,v)for x in r]for r in rectangles]
        if max(map(min,intervals))<=min(map(max,intervals)):return True
    return False
zones=[(-1348,-1288,508,534),(-1288,-1228,496,520),(-1228,-1168,484,506),
    (-1168,-1108,472,492),(-1108,-1048,460,478),(-1048,-1019,454,464),(1245,1400,-108,-69)]
def secondary(p):
    out,q=frame(p)
    if q is None:return out
    ids=[i for i in range(62)if i not in q]
    triples=list(triple([p[i]for i in ids],1))
    for group in sorted(triples,key=lambda t:t[::-1]):
        selected=[ids[i]for i in group]
        for zone,box in enumerate(zones):
            if window([p[i]for i in selected],box):
                out.append(f'window {zone} '+' '.join(map(str,selected)))
    out.append(f'triples {comb(len(ids),3)} {len(triples)}')
    return out
def steepest(pts,w):
    lo=Q(0);hi=Q(439,395)
    # A nonnegative slope m admits an intercept iff all differences satisfy
    # m * (dx - w) <= dy + w. Direct inequalities in slope, including zero.
    for p,q in permutations(pts,2):
        x,y=minus(p,q)
        a=x-w;b=y+w
        if a>0:hi=min(hi,b/a)
        elif a<0:lo=max(lo,b/a)
        elif b<0:return None
        if lo>hi:return None
    return hi
def aperture(p):
    out,q=frame(p)
    if q is None:return out
    ids=[i for i in range(62)if i not in q]
    for k in (1396,899):
        w=Q(k,1396);poss=[]
        # Only triples which already fit a line of some slope enter the positive-slope search.
        for trio in triple([p[i]for i in ids],w):
            t=[ids[i]for i in trio]
            y=steepest([p[j]for j in t],w)
            if y is not None:poss.append((y,t))
        out.append(f'width {k} 1396 triples {comb(len(ids),3)} feasible {len(poss)}')
        if poss:
            best=max(x for x,t in poss);out.append(f'slope {best.numerator} {best.denominator}')
            for x,t in sorted(poss,key=lambda v:v[1][::-1]):
                if x==best:out.append('trio '+' '.join(map(str,t)))
    return out
def changed(i,q):
    p=P.copy();p[i]=q;need(len(set(p))==62,'collision');return p
def variants():
    return [P,P[::-1],P[17:]+P[:17],changed(57,(623,-34)),changed(0,(0,110)),
            changed(61,(635,-319)),[(x+3,y-7)for x,y in P],[(y,-x)for x,y in P]]
def samples(b):
    yield from variants()
    if b in (71,73):return
    for n in (3,4,5,7,9,11):
        for i in range(0,62,4):yield [P[(i+17*j)%62]for j in range(n)]
    for ns in [(0,1,2,27),(14,19,61,52),(1,3,4,24),(59,52,35,26,55),
        (2,11,22,57),(2,11,22,57,54,56,61),(2,11,22,57,30,39,50)]:
        yield [P[i]for i in ns]
    yield [(0,0),(5,0),(0,5),(5,5)]
    yield [(0,0),(1,0),(2,0),(3,0),(4,1)]
    if b in (69,70):
        yield [];yield [P[0]];yield [P[0],P[1]]
def result(b,p):
    if b==69:return [summarize(p,w)[0]for w in [0,1]]
    if b==70:return [list(summarize(p,w))for w in [0,1]]
    if b==71:return secondary(p)
    if b==72:return str(strip(p))
    if b==73:return aperture(p)
    raise ValueError('unlisted program')
def observe(b,p,txt):
    lines=txt.splitlines()
    if b==69:
        out=[];need(len(lines)==2,'two prices')
        for i,line in enumerate(lines):
            w,n,x,y,h=map(int,line.split())
            need(w==i and abs(x)+abs(y)>0,'improper line')
            count=sum(abs(2*(u*x+v*y)-h)<=w*(abs(x)+abs(y))for u,v in p)
            need(count==n,'unsupported count')
            out.append(n)
        return out
    if b==70:
        raw=[list(map(int,x.split()))for x in lines]
        need([x[0]for x in raw]==[0,1],'two-line width')
        return [x[1:]for x in raw]
    if b==72:
        n,d,m=map(int,txt.split())
        select=[x for i,x in enumerate(p)if m>>i&1]
        need(m>=0 and not m>>len(p) and len(select)==min(4,len(p)) and d>0,'invalid mask')
        need(level(select)==Q(n,d),'not attained')
        return str(Q(n,d))
    return lines
