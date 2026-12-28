"""Fixed schedules for the seven possible repairs. Python 3.11+, standard library."""
from collections import Counter
from itertools import combinations,permutations,product
from math import comb,gcd
from pathlib import Path
import json
from compare import run,stream,sha

K=Path(__file__).resolve().parent
EDGES=list(combinations(range(4),2))
PAIRS=list(combinations(range(7),2))
SIDES=list(permutations(range(7),2))
SIGNS=(1,-1,-1,-1,-1,1,1)

def signed(w):
    a,b,c,d=w
    return (a*b,-a*c,-a*d,-b*c,-b*d,c*d,0)

def measure(g,x):
    return -sum(a*b for a,b in zip(g,x,strict=True))

def witness(i,j):
    # See CutPairs.porch. Form only the first shape from lengths.
    # The second follows algebraically from the two competing repairs.
    q=signed((1,7,-3,-5))
    h=393-2*(q[j]-q[i])
    cuts=[21,21,h,21,21,21,21]
    groups=[{0},{1},{2},{3},{0,1},{0,2},{0,3}]
    edges=[sum(n for n,g in zip(cuts,groups) if (a in g)!=(b in g)) for a,b in EDGES]
    x=[s*n for s,n in zip(SIGNS,edges)]
    x.append(-sum(x))
    raw=x.copy()
    raw[i]-=14
    y=raw.copy()
    y[j]+=14
    last=measure(signed((1,2,-4,1)),x)
    assert last==measure(q,y) and x[:6]!=y[:6] and sum(y)==0
    return x,y,raw+[last]

def choices():
    for a,b,c in product(range(-4,5),repeat=3):
        if (a or b or c)<=0 or gcd(a,b,c)!=1:continue
        w=(a,b,c,-a-b-c)
        k=sum(max(x,0) for x in w)
        if k<=4:yield w,k

def price(k,d):
    return (6*d,d+2*((d+3)//4),d+(d+6)//7+(d+4)//7,d)[k-1]

def count(masks,k,d,n):
    # Count every unordered multiset of n primitive readings. Group by
    # equality pattern only for speed. Different directions keep their votes.
    if n<d:return 0,0
    if k==1:
        # Exactly one reading per edge. Each of the six edges needs d copies.
        assert len(masks)==6 and len(set(masks))==6
        return (comb(n-6*d+5,5) if n>=6*d else 0,int(n==6 and d==1))
    m=n-d
    assert m<32
    # 21 separate six-bit counters. Stop on the very first overflow.
    def pack(bits):
        return sum(((bits>>i)&1)<<(6*i) for i in range(21))
    ones=pack((1<<21)-1)
    guard=ones<<5
    initial=(31-m)*ones
    groups=[(pack(key),[(comb(size+r-1,r),comb(size,r)) for r in range(n+1)])
            for key,size in Counter(masks).items()]
    def visit(start,left,state):
        if not left:return 1,1
        total=fresh=0
        for pos in range(start,len(groups)):
            extra,multi=groups[pos]
            nxt=state
            for r in range(1,left+1):
                nxt+=extra
                if nxt&guard:break
                all_tail,distinct_tail=visit(pos+1,left-r,nxt)
                total+=multi[r][0]*all_tail
                fresh+=multi[r][1]*distinct_tail
        return total,fresh
    return visit(0,n,initial)

def build():
    models=[witness(i,j) for i,j in SIDES]
    for (i,j),(x,y,z) in zip(SIDES,models):
        yield (0,i,j,0,0,*z,*x,*y)
    library=[]
    for w,k in choices():
        g=signed(w)
        mask=sum((g[i]==g[j])<<p for p,(i,j) in enumerate(PAIRS))
        values=[measure(g,r) for x,y,_ in models for r in (x,y)]
        assert all(values[2*p+1]-values[2*p]==14*(g[i]-g[j])
                   for p,(i,j) in enumerate(SIDES))
        library.append((k,mask))
        yield (1,*w,k,mask,*values)
    for k in range(1,5):
        masks=[u for size,u in library if size<=k]
        for d in range(1,6):
            top=price(k,d)
            for n in [top-1,top]:
                yield (2,k,d,n,0,*count(masks,k,d,n))

def control(rows):
    for f,h in json.loads((K/'origin/pins.json').read_bytes())['inside'].items():
        assert sha((K/f).read_bytes())==h,f
    assert stream(rows)==(K/'results/rows.txt').read_bytes()
    assert Counter(r[0] for r in rows)=={0:42,1:121,2:40}
    for k in range(1,5):
        masks=[r[6] for r in rows if r[0]==1 and r[5]<=k]
        totals=[r[5] for r in rows if r[0]==2 and r[1]==k]
        fresh=[r[6] for r in rows if r[0]==2 and r[1]==k]
        assert all(x<=y for x,y in zip(fresh,totals))
        assert not any(totals[::2]) and all(totals[1::2])
        assert totals[1]==[1,364,276,16][k-1]
        print('Capacity',k,'directions',len(masks),'profiles',len(set(masks)),
              'optimum counts d=1..5',*totals[1::2], 'without repeats',*fresh[1::2])
    assert [price(k,3) for k in range(1,5)]==[18,5,5,3]
    print('PASS all 42 physical rivals, 121 directions, 20 optima and 20 cheaper obstructions')

spec=dict(run='Room A · #007 · Five fresh readings',date='27 Dec 2026',
 question='If a new reading can be wrong as well, how many must we buy to guarantee the six distances?',
 scope='One unknown faulty entry in eight at most. Fixed extra readings with at most t replacements and e marked blanks. Count optimal primitive multisets at separations 1 through 5 and capacities 1 through 4.',
 python='Enumerate balanced vectors. Predict both outputs by the signed lengths. Group identical tie patterns with exact multiplicities and pack their counters into integers.',
 rust='Generate unit moves. Build binary coordinates for both shapes. Square each weighted sum. Enumerate primitive multisets directly with no profile compression.',
 shared='Same labeled sites, primitive convention, two Q rules, 42 prescribed witnesses and numeric order. Both count repetitions. All readings of a plan are fixed before seeing the slip.',
 finding='One hidden replacement costs five fresh readings at both two and three pairs. Two replacements cost nine and seven.',
 breakdown='42 pairs of rival histories, 121 primitive directions, 5,082 paired measurements, 20 optimum counts with and without repeats plus 20 tests one reading short.',
 limits='The comparison covers d = 1 to 5. The two proof routes cover every budget. The guarantee concerns the geometry. The name of the original question can stay ambiguous.',
 receipt='python3 -B check.py · results/Comparison.txt · results/rows.txt')

if __name__=='__main__':run(__file__,spec,build,control,5)
