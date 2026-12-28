"""Literal trial reports and deletion counts. The reference mark is applied
before any losses are made. No collision is allowed between different answers."""
from collections import Counter
from functools import cache
from fractions import Fraction
from itertools import combinations
from compare import run,stream

def cost(d,n):
    h=min(n,d+1)
    return h*(d+1)-h*h//2

def ink(d,n,x,y):
    h=min(n,d+1)
    if h%2:return (x+(2*(d+1)-h)*y)%cost(d,n)
    q,i=divmod(y,h//2)
    span=d+1-h//2
    return i*(2*span)+(x+q*span)%(2*span)

@cache
def sale_views(x,s):
    # Each combination is a particular ordered sublist of distinct IDs.
    original=tuple(range(1,x+1))
    total=0
    for kept in combinations(original,s):
        assert (kept==original)==(x==s)
        total+=1
    return total

def literal(d,n):
    m=cost(d,n)
    evidence={}
    count=Counter()
    for trial in range(1<<n):
        y=trial.bit_count()
        initial=Fraction(n-y,n)
        for mask in range((1<<n)-1):
            g=mask.bit_count()
            if g>d:continue
            f=(trial&~mask).bit_count()
            raised=Fraction(n-g-f,n-g)>initial
            for s in (0,2,7):
                for x in range(s,s+d-g+1):
                    tag=ink(d,n,x,y)
                    assert 0<=tag<m
                    key=(0,d,n,s,g,f,tag)
                    flags=int(s==x)+2*(f<y)+4*raised
                    values=(x-s,y-f,flags)
                    assert evidence.setdefault(key,values)==values,key
                    count[key]+=sale_views(x,s)
    for s in (0,2,7):
        for g in range(n+1):
            for f in range(n-g+1):
                for tag in range(m+1):
                    key=(0,d,n,s,g,f,tag)
                    yield (*key,*evidence.get(key,(-1,-1,-1)),count[key])

def diamond(d,n):
    h=min(n,d+1);c=h//2
    return [(x,y)for y in range(h)for x in range(abs(y-c),d+1-abs(y-c))]

def geometry(d,n):
    grid=diamond(d,n)
    m=cost(d,n)
    assert len(grid)==m and {ink(d,n,x,y)for x,y in grid}==set(range(m))
    yield (1,d,n,0,0,0,0,m)
    for y in range(n+1):
        yield (2,d,n,y,0,0,0,*(ink(d,n,x,y)for x in (0,1,7,523)))

def variants(d,n):
    cells=diamond(d,n)
    m=len(cells)
    for a in range(m):
        for b in range(m):
            full=len({(a*x+b*y)%m for x,y in cells})==m
            # Translation invariance permits testing each signed sales difference at row zero.
            safe=all((a*dx+b*dy)%m!=0 for dy in range(min(d+1,n))
                 for dx in range(dy-d,d-dy+1) if dx or dy)
            yield (3,d,n,a,b,0,0,int(full),int(safe))

def build():
    for d in range(7):
        for n in range(1,7):yield from literal(d,n)
    for d in range(41):
        for n in range(1,44):yield from geometry(d,n)
    for d in range(9):
        for n in range(1,11):yield from variants(d,n)

def control(rows):
    print('Rows by kind',sorted(Counter(r[0]for r in rows).items()))
    actual=[r for r in rows if r[0]==0]
    print('Full histories represented',sum(r[-1]for r in actual),'possible visible inputs',sum(r[-1]>0 for r in actual))
    assert all(not r[-1] and r[-4:-1]==(-1,-1,-1) for r in actual
               if r[4]==r[2] or r[4]>r[1] or r[6]==cost(r[1],r[2]))
    assert {r[9]for r in actual}=={-1,0,1,2,3,6,7}
    assert all(not (r[9]&4) or r[9]&2 for r in actual if r[-1])
    assert [r[-1]for r in rows if r[:2]==(1,4) and r[2]<=6]==[5,8,11,12,13,13]
    assert (0,4,4,7,2,0,ink(4,4,9,1),2,1,6,432)in rows
    print('PASS example 7 sales, two blanks, mark',ink(4,4,9,1),'recovers two losses, one failure and an inflated rate')
    assert ink(4,4,0,0)==ink(4,4,0,4)
    print('REJECT all blanks. Both extreme rosters can have mark zero.')
    pairs=lambda d,n:[(r[3],r[4])for r in rows if r[:3]==(3,d,n) and r[-1]]
    assert pairs(4,4)==[(2,3),(2,9),(10,3),(10,9)]
    assert not pairs(5,4)
    print('PASS 12 marks. All unit sales slopes fail, but',pairs(4,4),'work.')
    print('PASS 16 marks at d=5 with four trials. No two-coefficient formula at this price.')
    green=[r[1:5]for r in rows if r[0]==3 and r[-2:]==(1,0)]
    assert (1,2,1,0) in green
    print('REJECT trusting just the witness set. A bijection on the set can miss a real collision.',green[:3])
spec=dict(run='Room A · #027 × #029 · The clipped roster',date='28 Dec 2026',
 question='How many values does one mark need when lost sales and hidden trials share the same allowance?',
 scope='One truthful visible trial required. Positioned blanks. Sales in their original order. Literal d=0 to 6 and N=1 to 6, geometry d through 40 and N through 43, alternative formulas d through 8 and N through 10.',
 python='Build all trial patterns and all nonempty disclosures. Count ordered subsequences of a canonical book. Read the change in rates as exact fractions. Test candidate offsets by signed differences.',
 rust='Start with visible counts, search the rectangle of shortages and compute multiplicity from four binomial coefficients. Count cells in rotated squares. Test candidate marks by complete rectangles.',
 shared='Same shared allowance, trial positions, examples and target formula. The Rust marks use the same construction with another expression for each phase. The two implementations share a row format and a comparator.',
 finding='At allowance four the mark prices are 5, 8, 11, 12 and then 13. Mark 9 with seven visible sales and two visible passes out of four recovers two lost sales and one hidden failure.',
 breakdown='Decoded shortages, three flags, multiplicity, impossible observations, geometric maxima, sample tags and proposed single-remainder alternatives.',
 limits='Only the paired proofs cover arbitrary sizes. Distinct marks on a lower witness family do not alone ensure correct decoding. The grids count canonical sales IDs and do not model intent.',
 receipt='python3 -B check.py · results/Comparison.txt · results/rows.txt')
if __name__=='__main__':run(__file__,spec,build,control,7)
