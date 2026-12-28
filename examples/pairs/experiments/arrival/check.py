"""The order has to be chosen from what is visible at the time.
Compute from signed columns. A second reader starts at binary coordinates.
"""
from collections import defaultdict,Counter
from itertools import permutations,product,combinations_with_replacement
from math import comb,gcd
from pathlib import Path
import json
from compare import run,stream,sha

K=Path(__file__).resolve().parent
L=2489716429200
SITES=tuple(permutations(range(7),2))
SIGNS=(1,-1,-1,-1,-1,1,1)

def column(w):
    a,b,c,h=w
    return (a*b,-a*c,-a*h,-b*c,-b*h,c*h,0)

def dot(g,x):
    return -sum(u*v for u,v in zip(g,x,strict=True))

def flip(x):
    return tuple(s*a for s,a in zip(SIGNS,x,strict=True))

porch=column((1,2,-4,1))
dust=column((1,7,-3,-5))
def label(i,j):return porch[i]-dust[j]

def packet(i,j,tiny):
    if tiny:
        edge=[5,23,5,24,4,24,29]
    else:
        assert L%label(i,j)==0
        edge=[4*L,22*L,4*L,22*L,4*L,22*L,26*L-2*(L//label(i,j))]
    x=flip(edge)
    H=sum(x)
    assert H and dot(dust,x)-dot(porch,x)==H*label(i,j)
    y,z=list(x),list(x)
    y[i]-=H
    z[j]-=H
    q=dot(porch,y)
    assert q==dot(dust,z) and sum(y)==sum(z)==0 and y[:6]!=z[:6]
    return tuple(edge+[q]),flip(y),flip(z)

def probes():
    for a,b,c in product(range(-4,5),repeat=3):
        if (a or b or c)<=0 or gcd(a,b,c)!=1:continue
        w=(a,b,c,-a-b-c)
        k=sum(map(abs,w))//2
        if k<=4:yield k,w

def group_prices(library,keys,k):
    # keys are bit indices of the directed pairs within the group.
    # Count multisets grouped by their contribution restricted to these pairs.
    # A completely silent probe can never occur in a shortest positive plan.
    counts=Counter(tuple((mask>>p)&1 for p in keys) for fee,mask in library if fee<=k)
    counts.pop((0,)*len(keys),None)
    groups=list(counts.items())
    ceiling={1:15,2:7,3:5,4:5}[k]
    best=[None]*6
    def visit(pos,size,mass,scores):
        if pos==len(groups):
            d=min(scores)
            # A shortest plan for d cannot reach d+1. Deleting any
            # one row there would leave enough to meet d.
            if 1<=d<=5:
                if best[d] is None or size<best[d][0]:best[d]=[size,0]
                if size==best[d][0]:best[d][1]+=mass
            return
        if min(scores)>5:return
        mask,many=groups[pos]
        for r in range(ceiling-size+1):
            visit(pos+1,size+r,mass*comb(many+r-1,r),scores)
            scores=[u+v for u,v in zip(scores,mask)]
    visit(0,0,1,[0]*len(keys))
    assert all(best[1:])
    return best

def early_price(k,d):
    return (6*d,d+2*((d+3)//4),d+(d+6)//7+(d+4)//7,d)[k-1]

def middle_price(k,d):
    return (3*d,d+(d+2)//3,d,d)[k-1]

def build():
    groups=defaultdict(list)
    tiny=[]
    for idx,(i,j) in enumerate(SITES):
        u=label(i,j)
        groups[u].append(idx)
        raw,y,z=packet(i,j,False)
        yield 0,0,i,j,0,*raw,*y,*z
        if u==-7:
            raw,y,z=packet(i,j,True)
            tiny.append((raw[-1],idx,y,z))
            yield 0,1,i,j,0,*raw,*y,*z
    tiny.sort()
    assert [q for q,*_ in tiny]==[349,353,357,373]
    library=[]
    for fee,w in probes():
        g=column(w)
        mask=sum((g[i]!=g[j])<<p for p,(i,j) in enumerate(SITES))
        values=[dot(g,flip(s)) for _,_,y,z in tiny for s in (y,z)]
        library.append((fee,mask))
        yield 1,*w,fee,mask,*values
    for k in range(1,5):
        for u,keys in groups.items():
            prices=group_prices(library,keys,k)
            for d,price in enumerate(prices[1:],1):
                yield 2,k,u,d,0,*price
        for d in range(1,6):
            for s in range(6):
                req=max(0,d-s)
                yield 3,k,d,s,0,early_price(k,req),middle_price(k,req),d
    small=[tuple((mask>>p)&1 for _,p,_,_ in tiny) for fee,mask in library if fee<=2]
    for n,s in [(3,0),(4,0),(3,1)]:
        results=Counter()
        for plan in combinations_with_replacement(small,n):
            passes=sum((sum(col)+s>=3)<<i for i,col in enumerate(zip(*plan)))
            results[passes]+=1
        for mask in range(16):
            yield 4,n,s,mask,0,results[mask]

def control(rows):
    for f,h in json.loads((K/'origin/pins.json').read_bytes())['inside'].items():
        assert sha((K/f).read_bytes())==h,f
    assert stream(rows)==(K/'results/rows.txt').read_bytes()
    assert Counter(r[0] for r in rows)=={0:46,1:121,2:600,3:120,4:48}
    packets=[r for r in rows if r[:2]==(0,0)]
    assert len({r[5:11] for r in packets})==1
    assert len({r[5:12] for r in packets})==30
    assert len({r[5:13] for r in packets})==42
    for k in range(1,5):
        for d in range(1,6):
            prices={r[2]:r[5]for r in rows if r[:2]==(2,k) and r[3]==d}
            assert prices[-7]==max(prices.values())==middle_price(k,d)
    print('PASS 42 competing pairs on six common numbers, 30 P groups and one pair per Q within each group')
    for n,s in [(3,0),(4,0),(3,1)]:
        hist=[r[5] for r in rows if r[:3]==(4,n,s)]
        assert sum(hist)==comb(20+n,n)
        assert hist[-1]=={(3,0):0,(4,0):18,(3,1):82}[n,s]
        if n==3 and s==0:
            separate=[sum(v for m,v in enumerate(hist) if (m>>i)&1) for i in range(4)]
            assert separate==[364,364,220,364]
            print('Three early, individual Q outcomes',*separate,'common',hist[-1])
        print('Ordered before Q',n,'reserved',s,'pass masks 0..15',*hist)
    print('PASS all 600 group minima and counts, 120 timing tests and 48 hindsight counts')

spec=dict(run='Room A · #007 · When the slip arrives',date='27 Dec 2026',
 question='Can a plan bought before the eighth number use the same price as a plan chosen after it?',
 scope='Four points, one possible old replacement among eight, fixed orders after six or seven entries, then reserved slots after eight. No fresh results guide the choices. Test capacities 1–4 and required separations 1–5.',
 python='Repair signed lengths algebraically. Group directions by equal effects and count multisets with binomial weights. Use the proved formulas for the prices at six, seven and eight.',
 rust='Solve for coordinate shifts by two direct measurements. Group by visible entries. Search directions generated by directed moves. Use separate counters per direction and actual lengths to test the prices.',
 shared='Both use the same two Q rules, seeds for binary coordinates and normalized primitive directions. Hidden errors and marked blanks are per response, counted over the two orders together.',
 finding='For one fresh error and two pairs per reading, ordering after six, seven or eight old numbers costs five, four or three. Three early choices never cover every Q on the little slip.',
 breakdown='46 rival packets, 121 primitive directions, 600 group prices with counts, 120 price tests with reserved slots, 48 counts by the set of Q values served.',
 limits='Both proof systems establish worst-case prices for every budget. Counts of optimal plans and sets served are finite computations. The test does not allow choosing later probes from fresh replies.',
 receipt='python3 -B check.py · results/Comparison.txt · results/rows.txt')
if __name__=='__main__':run(__file__,spec,build,control,5)
