"""Finite controls on graphs, circles, chords, measurement designs and colorings."""
from pathlib import Path
from itertools import combinations,permutations,product
from collections import Counter
from functools import lru_cache
from fractions import Fraction as F
from math import factorial
ROOT=Path(__file__).resolve().parent

def cases(i):
    if i==32:return list(permutations(range(7)))
    if i==35:return [(n,)for n in range(1,65)]
    if i==36:return [(n,)for n in range(-12,13)]
    if i==37:return [(m,)for m in range(4096)]
    if i==38:return [(m,)for m in range(4)]
    if i==39:return list(product(range(1,546),range(6)))
    if i==58:return list(product(range(-16,17),repeat=2))
    raise ValueError(i)

def views(p,closed):
    edges=[(0,1),(0,2),(0,3),(1,2),(1,4),(2,3),(4,5),(4,6)]
    if closed:edges.append((5,6))
    g=[set()for _ in p]
    for a,b in edges:g[p[a]].add(p[b]);g[p[b]].add(p[a])
    least=min(map(len,g))
    for v in range(7):
        order=[v];dist={v:0}
        for x in order:
            for y in g[x]:
                if y not in dist:dist[y]=dist[x]+1;order.append(y)
        assert len(dist)==7
        view=dist,[g[x]if dist[x]<=2 else None for x in range(7)]
        verdict=sum(any(len(g[z])==least for z in g[y])for y in g[v])==1
        yield view,verdict

def integral(n):
    z=F(2,n)
    # Terms are decreasing in magnitude from j=1, since z <= 2.
    term=lambda j:(-1)**j*z**(j+4)/((j+4)*factorial(j))
    high=sum(term(j)for j in range(31))
    low=high+term(31)
    price=lambda a:(a*n*n*10**8)//2
    assert price(high)==price(low)
    return price(low)

def chords(n):
    vs=[]
    for a,b in product((-1,1),repeat=2):
        v=[(0,0),(8*a,0),(n*b,8*b)]
        vs.extend(v[j:]+v[:j]for j in range(3))
    assert len(set(map(tuple,vs)))==12
    counts=Counter()
    for p,q in combinations(vs,2):
        x=y=0
        for (a,b),(c,d)in zip(p,q):
            u=a-c;v=b-d
            x+=u*u+v*v;y+=2*u*v+v*v
        counts[x,y]+=1
    def nonnegative(a,b):
        # 2(a + bφ) = 2a+b + b√5. Only square when signs oppose.
        u=2*a+b
        if b==0:return u>=0
        if b>0:return u>=0 or 5*b*b>=u*u
        return u>=0 and u*u>=5*b*b
    shortest=all(nonnegative(a-256,b)for a,b in counts)
    return [len(counts),*[v for (a,b),m in sorted(counts.items())for v in (a,b,m)],int(shortest)]

@lru_cache(None)
def groups():
    arr=[list(map(int,row.split()))for row in (ROOT/'corners.txt').read_text().splitlines()]
    assert len(arr)==50 and all(a and all(0<x<4096 for x in a)for a in arr)
    return arr

def packet(x,s):
    a,b,c,d=x
    data=(a+b,a+c+d,a+d,b+c+d,b+d,c)
    h=(-1,1,1,1,1,-1);u=((-2,4,-1,8,-2,4),(-7,3,5,21,35,-15))[s]
    return data+tuple(sum(j*k for j,k in zip(data,row)) for row in (h,u))

def held(n):
    hist=[(j,s,packet(x,s))for j,x in enumerate([(17,7,47,0),(16,6,47,1),(17,7,45,0)])for s in (0,1)]
    tagged=[body+(s,)*n for _,s,body in hist]
    balls=[{w[:i]+(u[i],)+w[i+1:]for i in range(8+n)for u in tagged}for w in tagged]
    if n==0:assert (22,64,17,54,7,47,71,797)in balls[0]&balls[3]
    result=[0]*4
    for i,j in combinations(range(6),2):
        if balls[i]&balls[j]:
            a,b,c=hist[i];x,y,z=hist[j]
            for p,v in enumerate([a!=x,c!=z,b!=y,True]):result[p]+=v
    return result

@lru_cache(None)
def support():
    s=[-1,*map(int,(ROOT/'colors.txt').read_text().strip())]
    affected=[[]for _ in s]
    for x in range(1,273):
        for y in range(x,546-x):
            triple=(x,y,x+y)
            assert not s[x]==s[y]==s[x+y]
            for j in set(triple):affected[j].append(triple)
    return s,affected

def solve(i,c):
    if i==32:
        out=[0]*4
        for j,((x,y),(u,v))in enumerate(zip(views(c,False),views(c,True))):
            for k,z in enumerate([x==u,y,v,x==u and y!=v]):out[k]+=int(z)<<j
        return out
    if i==35:return [integral(c[0])]
    if i==36:return chords(c[0])
    if i==37:
        live=sum(1<<j for j,s in enumerate(groups())if any(c[0]&v==0 for v in s))
        return [live,live.bit_count()]
    if i==38:return held(c[0])
    if i==39:
        x,color=c;old,incidence=support()
        v=old[:];v[x]=color
        return [sum(v[a]==v[b]==v[k] for a,b,k in incidence[x]),sum(v[j]!=v[546-j]for j in range(1,273))]
    if i==58:
        a,w=c
        steps=[(1,0),(0,a),(-1,w)]
        def twice(p):
            score=x=y=0
            for j in p:
                u,v=steps[j];score+=x*v-y*u;x+=u;y+=v
            return score
        orders=list(permutations(range(3)))
        raw=[twice(o)-twice(orders[0])for o in orders]
        assert all(x%2==0 for x in raw)
        codes=[(x//2,p.index(0)<p.index(1))for x,p in zip(raw,orders)]
        return [*[k for k,_ in codes],len(set(raw)),len(set(codes))]
    raise ValueError(i)

def inspect(i,rows):
    d=dict(rows)
    if i==32:
        assert d[tuple(range(7))][3]&1 and all(t[3]==((1<<p[0])|(1<<p[2]))for p,t in rows)
        return "All 5,040 renamings have exactly two observers with unchanged views and reversed answers. They are the renamed vertices 0 and 2."
    if i==35:
        assert d[1,]==[42862961] and all(0<z[0]*k*k<2*10**8 for (k,),z in rows)
        return f"At x = 1 the work fraction lies in [0.42862961, 0.42862962). At 1/64 it is {d[64,][0]} whole hundred-millionths, rounded down."
    if i==36:
        matches=[j for (j,),v in rows if (256,0,30)in list(zip(*[iter(v[1:-1])]*3,strict=True))]
        assert matches==[-8,0]and [j for j in matches if d[j,][-1]]==[0]
        assert all(sum(v[3:-1:3])==66 for _,v in rows)
        return "Both φ and φ − 1 give thirty length-two chords. Only at φ are those the shortest chords. At the reciprocal the 30 shorter chords have length 2(φ − 1)."
    if i==37:
        assert len({tuple(d[1<<j,]) for j in range(12)}|{tuple(d[0,])})==13
        assert d[192,]==d[768,]==d[3072,]and d[192,][1]==28
        return f"The 4,096 loss masks leave {len(set(v[0]for v in d.values()))} distinct corner patterns. Single losses separate. Three different pairs leave the same 28 corners."
    if i==38:
        assert [next(n for (n,),r in rows if r[j]==0)for j in range(4)]==[1,2,3,3]
        return "On these witnesses the first sufficient repeated tags have lengths 1 for the drawing, 2 for the packet, 3 for the design and 3 for everything."
    if i==39:
        old=support()[0]
        assert [p for p in range(1,273)if old[p]!=old[546-p]]==[182,207]
        assert d[364,old[182]][0]>0
        changes=[(p,t) for (p,t),v in rows if t!=old[p]and v[0]==0]
        return f"Among 2,725 actual repaints, {len(changes)} keep every sum valid. Fixing 364 by copying 182 creates a forbidden doubled sum."
    if i==58:
        assert d[3,-5][-2:]==[4,6]and d[1,-1][-1]<6 and all((v[-1]==6)==(a*b*(a+b)!=0)for (a,b),v in rows)
        return "At a=3, c=−5 one order bit splits four area readings into six. Across the grid a tie survives exactly on a=0, c=0 or a+c=0."
    raise ValueError(i)
