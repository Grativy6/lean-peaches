"""Two shared blanks. Work from column pairs, directed choices and equality partitions."""
from collections import Counter
from functools import cache
from itertools import combinations, permutations, product
from math import comb
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
from compare import run

U=range(16)
sigs=tuple(range(1,15))+tuple(range(17,31))
pairs=tuple(permutations(range(4),2))
def bits(n):return (i for i in range(n.bit_length())if n>>i&1)
def mask(indices):return sum(1<<x for x in indices)
def pack(xs,n):
    v=0
    for x in xs:v=(v<<n)+x
    return v
def canonical(xs,n):
    # Renumber every column, and independently choose its two bit names.
    # Keep the least sorted vector, encoded in base 2**n.
    def images():
        for p in permutations(range(n)):
            mapped=[sum((x>>j&1)<<i for i,j in enumerate(p))for x in xs]
            for offset in range(1<<n):yield tuple(sorted(x^offset for x in mapped))
    return pack(min(images()),n)
def faces():
    # Visible pair (a,b) rules out exactly the opposite pattern.
    patterns=[mask(x for x in U if x>>i&1==a and x>>j&1==b)
              for i,j in combinations(range(4),2)for a,b in product(range(2),repeat=2)]
    for s in range(1<<16):
        count=restore=0
        for group in patterns:
            one=s&group
            if not one:count+=1
            elif one.bit_count()==1:restore|=one
        if count:restore=s
        minimal=int(not count and restore==s)
        yield 0,0,s,0,count,restore,minimal,canonical(tuple(bits(s)),4)if minimal else 0,0,0

def possible(t,a,b):
    return (1-(t>>a&1))+(t>>b&1)+(t>>4)<=1
allow={t:mask(j for j,(a,b)in enumerate(pairs) if possible(t,a,b))for t in sigs}
@cache
def available(ts):
    answer=4095
    for t in ts:answer&=allow[t]
    return answer

def partitions(n):
    if n==0:
        yield ()
        return
    for part in partitions(n-1):
        for c in range(max(part,default=-1)+2):yield part+(c,)
def unfold(ts,p):
    g=iter(p)
    return (0,15)+tuple((t&15)+(16<<next(g))if t&16 else t for t in ts)
def serial(p):
    k=0
    for a in p:k=5*k+a
    return k

def count(xs,n):
    # For fixed blanks every admissible centre must agree with the
    # first visible word or one of its single-bit neighbours.
    hits=0
    for h,k in combinations(range(n),2):
        keep=(1<<n)-1-(1<<h)-(1<<k)
        for flip in (0,*(1<<i for i in bits(keep))):
            y=xs[0]^flip
            hits+=all(((x^y)&keep).bit_count()<=1 for x in xs)
    return hits
def ground(xs,n):
    c=count(xs,n)
    drops=[count(xs[:i]+xs[i+1:],n)for i in range(len(xs))]
    recovered=mask(i for i,v in enumerate(drops)if v)
    minimal=int(c==0 and all(drops))
    return c,recovered,minimal,canonical(xs,n)if minimal else 0,drops[0],drops[1]

def anchored(pivot):
    for length in range(5):
        for other in combinations([t for t in sigs if t!=pivot],length):
            ts=tuple(sorted(other+(pivot,)))
            w=available(ts)
            key=mask(ts)
            repair=key if w else mask(t for t in ts if available(tuple(x for x in ts if x!=t)))
            keep=int(not w and repair==key)
            first=0
            if w:
                i,j=pairs[next(bits(w))]
                first=1+4*i+j
            yield 1,pivot,key,0,w.bit_count(),repair,keep,first,0,0
            if not keep:continue
            for p in partitions(sum(t>>4 for t in ts)):
                yield 2,pivot,key,serial(p),*ground(unfold(ts,p),5+max(p))

def controls():
    # Keep the full width when a reference row disappears. Include files with fewer holes.
    for f in product('01?',repeat=6):
        if f.count('?')>2:continue
        serial0=int(''.join(f).replace('?','2'),3)
        allowed=mask(j for j,x in enumerate((0,15,17,18,34))
                     if sum(a!='?'and a!=b for a,b in zip(f,format(x,'06b')))<=1)
        yield 4,0,serial0,0,allowed,0,0,0,0,0
def build():
    yield from faces()
    for p in (17,19):yield from anchored(p)
    yield 3,0,0,0,*ground((0,15,51),6)
    yield from controls()

def control(rows):
    types=Counter(row[0]for row in rows)
    assert types=={0:65536,1:41708,2:91,3:1,4:496} and len(rows)==107832
    print('PASS stages',dict(types))
    four=Counter()
    anchors=Counter()
    ground_shapes=Counter()
    selected=set()
    for k,z,m,p,c,d,q,r,a,b in rows:
        if k==0 and q:
            four[m.bit_count(),r]+=1
        if k==1 and q:
            selected.add((z,m))
            anchors[m.bit_count()+2]+=1
        if k==2:
            assert (z,m) in selected
            assert c==0 and d&~3==((1<<(2+m.bit_count()))-1)&~3
            assert q==int(a>0 and b>0)
            if q:
                assert not p and m.bit_count()<=3
                ground_shapes[2+m.bit_count(),r]+=1
        if k==4 and c&3==3:
            assert bool(c&8)==bool(c&16)
    assert len(selected)==49 and anchors=={4:14,5:26,6:9}
    assert sum(four.values())==240 and len(four)==5 and four[8,19246575]==24
    assert sum(ground_shapes.values())==22 and len(ground_shapes)==6
    def decode(n,size,v):return tuple((v>>i*n)&((1<<n)-1)for i in reversed(range(size)))
    for n,data in [(4,four),(5,ground_shapes)]:
        for (size,r),mult in sorted(data.items()):
            xs=decode(n,size,r)
            assert count(xs,n)==0 and all(count(xs[:i]+xs[i+1:],n)for i in range(size))
            print('PASS width',n,'size',size,'representative',xs,'records',mult)
    print('PASS 49 sets critical with anchors fixed. After restoring exterior identities, 91 layouts, 22 critical including the anchors.')
    print('CONTROL nine apparent six-row rivals, all lose essentiality after checking the anchors.')
    assert ground((0,15,51),6)[2:]==(1,1011,12,12)
    phase=[row for row in rows if row[0]==4]
    assert [sum((v[4]&m)==m for v in phase)for m in [3+8,3+16,6+8,6+16]]==[3,3,3,0]
    first=int('012211',3)
    assert any(t[2]==first and t[4]&14==14 and not t[4]&16 for t in phase)
    print('CONTROL 18 vs 34 agree on all files covering 0 and 15. After replacing 0 with 17, three files vs none. Try 01??11.')
card=dict(run='Eight neighbours · Keep the two reference rows?',date='27 Dec 2026',
 question='How many originals can be indispensable to expose failure with two common blanks and one possible error per row?',
 scope='All four-bit families. Normalized tests of two named rows at distance four, outside-position assignments, a six-bit triple and a change-of-reference test.',
 python='Find absent projections and work with directed pairs of visible positions. Generate partitions recursively and test centres next to the first original. Apply every column permutation and reversal.',
 rust='Generate concrete files, enumerate possible signature sets recursively and expand positions by assigning labels. Count all deletion cases and normalize by translating candidate roots to zero.',
 shared='Binary alphabet, common hidden positions, per-original error budget, two distinguished rows in the reduction. The scope reduction and shape equivalence require human review.',
 finding='Eight suffice and are sharp. All 24 minimal failures of size eight on four bits have the same shape. Keeping the reference rows fixed can falsely make a larger group look minimal.',
 breakdown='65,536 four-bit families. 41,708 reference tests. 91 restored layouts, one separate triple, 496 six-bit control files. 107,832 records.',
 limits='Lean and Rocq establish the width-independent eight bound, the reduction above seven and the reference control. The finer shape census uses a human reduction and finite computation.',
 receipt='python3 -B check.py · inputs.json · CARD.md')
if __name__=='__main__':run(__file__,card,build,control,4)
