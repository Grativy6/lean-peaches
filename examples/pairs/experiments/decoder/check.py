"""One decoder for all. Exact binomial sums and a weighted search on compatible set pairs."""
from collections import defaultdict,Counter
from itertools import combinations,permutations
from functools import cache
from compare import run,stream
from pathlib import Path
def scan(d):
    # S(n+1)=2S(n)-choose(n,46). Compute with unbounded integers.
    s,c=1,0
    answers=defaultdict(set)
    base=1<<(d-1)
    for n in range(64*base):
        if s%(base*2)==0:answers[n%base].add(n//base)
        s=2*s-c
        if n==45:c=1
        elif n>=46:c=(n+1)*c//(n-45)
    return answers
def lists(a,w):
    return {key:frozenset(n%(1<<w)for n in val)for key,val in a.items()}
def cell(S,w):
    j=w-(len(S).bit_length()-1)
    v=min(S)
    assert v<(1<<j) and S==frozenset(range(v,1<<w,1<<j))
    return j,v
def joint(U,V,w,online):
    # Each vertex matches a whole distinct set on the left to one on the right.
    # Weights include all drawers that can use that match. Pairwise containment
    # suffices for this laminar family. A tree match must also preserve common bits.
    L=Counter(U.values());R=Counter(V.values())
    pairs=sorted(((min(L[x],R[y]),x,y)for x in L for y in R if len(x)==len(y)),key=lambda p:-p[0])
    def depth(a,b):
        z=min(a)^min(b)
        return min(cell(a,w)[0],cell(b,w)[0],(z&-z).bit_length()-1 if z else w)
    def agree(x,y,r,s):
        if x==r or y==s or len(x&r)!=len(y&s):return False
        return not online or depth(x,r)==depth(y,s)
    edges=[sum(1<<j for j,(_,r,s) in enumerate(pairs)if i<j and agree(x,y,r,s))for i,(_,x,y)in enumerate(pairs)]
    @cache
    def best(pool):
        if not pool:return 0
        first=pool&-pool;i=first.bit_length()-1
        return max(best(pool^first),pairs[i][0]+best(pool&edges[i]))
    return best((1<<len(edges))-1)
def translated(a,b,f):
    return sum((Counter(frozenset(f(x)for x in val) for val in a.values())&Counter(b.values())).values())
def score(a,b,w):
    fixed=translated(a,b,lambda x:x)
    private=sum((Counter(map(len,a.values()))&Counter(map(len,b.values()))).values())
    return fixed,joint(a,b,w,True),joint(a,b,w,False),private
def trial(p,flips):
    def f(x):
        q=x%4
        return (x-q+p[q])^(((flips>>q)&1)*4)
    return f
def build():
    levels={}
    for d in range(8,13):
        x=scan(d)
        for i,b in x.items():
            for y in b:yield 1,d,i,y,0,i+(y<<(d-1))
        for w in range(7):
            level=levels[d,w]=lists(x,w)
            for i,b in level.items():
                j,v=cell(b,w)
                yield 2,d,w,i,0,j,v,len(b)
    for d,e in combinations(range(8,13),2):
        for w in range(7):
            yield 3,d,e,w,0,*score(levels[d,w],levels[e,w],w)
    # A small alphabet of common decoders, tried independently of the optimizer.
    for w in range(2,7):
        for p in permutations(range(4)):
            tag=sum(v<<(2*i)for i,v in enumerate(p))
            for flips in range(1 if w==2 else 16):
                f=trial(p,flips)
                early=all(f(i)%2==f(i+2)%2 for i in (0,1))
                yield 4,w,tag,flips,0,int(early),translated(levels[9,w],levels[11,w],f)
def control(rows):
    data={tuple(row[:5]):row[5:]for row in rows}
    print('Rows by family',sorted(Counter(x[0]for x in rows).items()))
    for d in range(8,13):
        for w in range(7):
            wanted=[8,11,13,11,15][d-8]*(1<<w)+sum(n*(1<<max(0,w-k)) for k,n in enumerate((8,10,11,4,4),2))
            assert sum(r[-1]for r in rows if r[:3]==(2,d,w))==wanted
    answers=[]
    for d,e in combinations(range(8,13),2):
        for w in range(7):
            scores=data[3,d,e,w,0]
            assert list(scores)==sorted(scores) and max(scores)<=min([sum(r[:3]==(2,i,w) for r in rows)for i in(d,e)])
            if (d,e)==(9,11):answers.append(scores)
    assert answers==[(48,48,48,48)]*2+[(45,45,46,48),(43,43,44,48)]+[(42,43,44,48)]*3
    for w in range(2,7):
        pool=[r for r in rows if r[:2]==(4,w)]
        assert len(pool)==(24 if w==2 else 384)
        assert (max(r[-1]for r in pool if r[-2]), max(r[-1]for r in pool))==answers[w][1:3]
        assert data[4,w,228,0,0]==(1,answers[w][0])
        assert data[4,w,108,0,0]==(1,answers[w][1])
        assert data[4,w,120,2 if w>2 else 0,0]==(0,answers[w][2])
    print('PASS #111 moving counts through six extra bits and all 70 optimal comparisons.')
    print('PASS explicit witnesses over the two target depths',answers)
    print('REJECT separate translators as a shared decoder. At four bits',answers[4][-1],'versus',answers[4][-2])
    f=Path(__file__).resolve().parent/'results/rows.txt'
    if f.is_file():assert f.read_bytes()==stream(rows)
spec=dict(run='One decoder for all · Room A · #111 with #110',date='28 Dec 2026',
 question='After renaming the drawers, how many complete word lists agree with fixed words, one progressive decoder, a whole-word decoder or private decoders?',
 scope='Divisibility of the partial binomial sum through 46. All ten pairs of depths 8 to 12, zero to six extra bits. A score counts pairs of drawers with identical translated sets.',
 python='Use exact integer sums and the last binomial coefficient. Search for maximum weight among compatible pairs of nested or disjoint word sets, with a common-prefix constraint for progressive decoding.',
 rust='Walk Pascal rows modulo 4096. Split both binary trees for progressive translation. For whole words refine the paired cells of two partitions and backtrack only where every piece has the right size.',
 shared='Both use the low bits first, one full period per depth, unordered sets and drawer bijections or partial matchings. Both classify agreement by equality of the complete word sets.',
 finding='Depths 9 and 11 both give 59 after one bit. With four new bits the four scores are 42, 43, 44 and 48.',
 breakdown='Passing endings, projected lists, seventy optimization results and 1,560 explicit decoder trials.',
 limits='The search stops at six bits. Extending to all larger widths uses the written cylinder argument. These are divisibility tests, not assertions of new powers of two.',
 receipt='python3 -B check.py · results/Comparison.txt · results/rows.txt')
if __name__=='__main__':run(__file__,spec,build,control,5)
