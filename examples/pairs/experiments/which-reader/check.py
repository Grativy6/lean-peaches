"""Start at the old row, then compare actual test schedules. The cut
control deletes consecutive entries from an occupied list, as on #064."""
from pathlib import Path
from itertools import product,combinations
from functools import cache
from collections import Counter
from math import comb,prod
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from compare import run

# The original Turn forward rule from Six switches, on the unswitched press.
def bit(x,i):return (x>>i)&1
def short(x):return (x&1)^(2*bit(x,1))^(3*bit(x,2))
def cell(x):return 4*short(x>>3)+short(x)
def turning(s,u,v,a):
    m=a^(1-s);z=u^m;w=v^m
    if not s:
        if z>=2:r=z-1
        elif z==int(w==0):r=0
        elif w:r=w+2
        else:return 12
    elif w:r=w+2
    elif z>=2:r=z-1
    elif z==0:r=0
    else:return 12
    return m*6+r


def histories():
    for x,i,g in product(range(64),range(6),range(2)):
        a=int(i>=3)
        t=turning(a,short(x),short(x>>3),(x&7).bit_count()%2)
        y=x^(1<<i)^(63*g)
        yield x,i,g,y,t,cell(y),16*a+cell(x)

def spectrum(d):
    # Exhaust all ordered row allocations from the empty row upward.
    for n in range(4*d+1):
        lines=[]
        for a in range(n+1):
            for b in range(n-a+1):
                for c in range(n-a-b+1):
                    w=(a,b,c,n-a-b-c)
                    if all(n-x>=d for x in w):lines.append(w)
        if lines:break
    # At the first feasible row total, count grids column by column
    # through their remaining capacities. Weight by choices of raw words.
    @cache
    def solve(room,k):
        if k==0:return (1,1,1)
        t=u=v=0
        for row in lines:
            if all(a<=b for a,b in zip(row,room)):
                x,y,z=solve(tuple(b-a for a,b in zip(row,room)),k-1)
                t+=x;u+=y*prod(comb(4,i)for i in row);v+=z*int(max(row)<=1)
        return t,u,v
    count,distinct,binary=solve((n,)*4,4)
    assert count
    return 4*n,n,len(lines),count,distinct,binary

TWELVE=[1,16,49,64,1,64,16,16,49,49,32,2]
TRUST={16,49}
EXTRA={1,32,33,64,*range(18,32,2),*range(35,49,2)}
def cuts():
    histories=[]
    for row,hole in enumerate((1,16,32)):
        stack=[x for x in range(66)if x not in (hole,65-hole)]
        for k in range(48):histories.append((row,k,set(stack[:k]+stack[k+17:])))
    for (i,b,p),(j,c,q) in combinations(histories,2):
        if i==j:continue
        diff=p^q
        w=sum(1<<x for x in diff)
        yield (3,i,b,j,c,0,w&0xffffffff,(w>>32)&0xffffffff,w>>64,
               sum(x in diff for x in TWELVE),len(TRUST&diff),len(EXTRA&diff))

def build():
    contacts=[set()for _ in range(32)]
    ledger=[{} for _ in range(64)]
    for x,i,g,y,t,c,r in histories():
        assert t not in ledger[y]
        ledger[y][t]=(r,g,i)
        contacts[r].add(c)
        yield 0,x,i,g,0,0,y,t,c,r,i+6*g,1<<r
    assert all(len(a)==3 for a in contacts)
    assert all(len(a)==12 and sorted(Counter(v[0]for v in a.values()).values())==[2]*6 for a in ledger)
    masks=[sum(1<<x for x in a)for a in contacts]
    for q in range(65536):
        a=[(q&m).bit_count()for m in masks]
        k=min(a)
        yield 1,q,0,0,0,0,q.bit_count(),k,a.index(k),a.count(k),32-a.count(0),sum(1<<i for i,v in enumerate(a)if v==k)
    for d in range(25):yield 2,d,0,0,0,0,*spectrum(d)
    yield from cuts()

def control(rows):
    assert Counter(r[0] for r in rows)=={0:768,1:65536,2:25,3:6912}
    print('PASS all 768 legal histories including their supplied-reader decision')
    table=[r for r in rows if r[0]==1]
    for d,n,k in [(1,8,90),(2,12,24),(3,16,1)]:
        mini=min(t[6] for t in table if t[7]>=d)
        cnt=sum(t[6]==mini and t[7]>=d for t in table)
        assert (mini,cnt)==(n,k)
        print('PASS',d,'visits use',n,'deliveries.',cnt,'shortest binary grids')
    assert table[1143][10]==23 and bit(table[1143][11],10)
    assert sum(r[9]==10 and r[6]in [0,1,2,8,9,10,18]for r in rows if r[0]==0)==0
    print('CONTROL seven old probes reach only 23 choices. Decision 10 goes untested.')
    for r in rows:
        if r[0]!=2:continue
        d=r[1]
        assert r[6]==4*((4*d+2)//3)
        assert r[9]==(90 if d==1 else [1,282,24][d%3])
        assert (r[10]!=0)==(d<=12)
        if d<=3:assert r[11]==r[9] and r[10]==(4**r[6])*r[9]
    print('PASS distances 0 to 24 with repetitions. All shortest sizes and counts. Distinct delivered words only up to 12 visits.')
    # Reconstruct disagreement addresses from the matched stream.
    pairs=[r for r in rows if r[0]==3]
    def members(w):return frozenset(x for x in range(66) if bit(w,x))
    delta={r[1:5]:members(r[6]+(r[7]<<32)+(r[8]<<64)) for r in pairs}
    assert min(r[9] for r in pairs)==3
    assert min(len(set(TWELVE)&s) for s in delta.values())==1
    assert delta[0,0,1,0]=={49,64}
    assert all(sum(x in s for x in TWELVE)==r[9] and len(TRUST&s)==r[10] and len(EXTRA&s)==r[11]
               for r in pairs for s in [delta[r[1:5]]])
    tiny={s for s in delta.values() if len(s)<=2}
    assert [w for w in combinations(range(66),2) if all(set(w)&s for s in tiny)]==[(16,49)]
    assert sum(r[10]==0 for r in pairs)==768 and min(r[11] for r in pairs if r[10]==0)==3
    # The two paths and the centre force the remaining eighteen reads.
    diffs=set(delta.values())
    assert all(set(d)in diffs for d in [(1,32,33,64),(0,32,33,64),(1,32,33,65)])
    for base in (17,34):
        edges=[{base+j,base+j+1} for j in range(14)]
        assert all(e|{1,64} in diffs for e in edges)
        assert [p for p in combinations(range(base,base+15),7)if all(set(p)&e for e in edges)]==[tuple(range(base+1,base+15,2))]
    print('CONTROL #064. One fresh wrong answer tolerated. Full data with a permanent wrong address can tie A and B at start 0.')
    print('PASS #064 pairs',len(delta),'including 768 ties on protected 16 and 49. Unique minimum at two protected, eighteen ordinary by the path witnesses.')
card=dict(run='P05 × P06 × #064 · Which reader?',date='28 Dec 2026',
 question='How many test deliveries identify the actual reader after a bad reply, a spoiled delivery or a lasting fault?',
 scope='The full Turn stamp, a known desk reader and 32 independent old-case exchange decisions. One fixed test list. Gen 1 #064 is a separate occupied-cut example.',
 python='Start from old rows. Collect affected cells. Search row allocations and count grids by remaining capacities. Delete list slices for #064.',
 rust='Invert Turn from stamps, count independent tests, complete the fourth row from deficits, and locate #064 positions by occupied rank.',
 shared='Writer, truthful group warning, one reversal, reference change, allowed reader structure and the unit of error. The same cut definitions and candidate protected plan.',
 finding='Eight clean deliveries, twelve for one individual reply error, sixteen for one spoiled batch. In #064 a permanent wrong address defeats even all 66 ordinary tests. Protect 16 and 49, then use eighteen others.',
 breakdown='768 physical histories, 65,536 cell selections, 25 visit targets and 6,912 pairs of #064 histories from different rows.',
 limits='Proofs in this kit cover the press, packet criterion and optimal fixed schedules. The persistent fault and #064 calculations have a finite comparison and pencil proof. The structure of a real reader needs independent inspection.',
 receipt='python3 -B check.py · inputs.json · CARD.md')
if __name__=='__main__':run(__file__,card,build,control,6)
