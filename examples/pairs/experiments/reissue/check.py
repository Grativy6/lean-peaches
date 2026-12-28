"""The returning-label desk. Python 3.11+, standard library only."""
from collections import Counter
from itertools import product,combinations,combinations_with_replacement
from pathlib import Path
from compare import run,sha,stream
import json,math
K=Path(__file__).resolve().parent
PAIRS=[4,5,6]

def partitions(n,k,top=None):
    """Group sizes in descending order. Include every empty label."""
    if not n:yield (0,)*k
    elif k:
        for g in range(min(n,top or n),0,-1):
            for rest in partitions(n-g,k-1,g):yield (g,)+rest

def worst(g):
    # At charge threshold t+1 the baseline penalty in each group is
    # (t-g)_+. Fill the g-t-1 free returns of large groups, then their
    # unit-price capacity. Opening a smaller group costs an extra unit.
    # Open the fewest of them by taking the largest ones first.
    high=[0]*len(g)
    for t in range(g[0]+1):
        base=sum(max(t-x,0)for x in g)
        free=sum(max(x-t-1,0)for x in g)
        large=sum(x for x in g if x>t)
        for r in range(1,len(g)):
            remaining=r-large
            penalty=base+max(0,r-free)
            for x in g:
                if remaining<=0:break
                if x<=t:
                    remaining-=x
                    penalty+=1
            high[r]=max(high[r],r*(1+t)-penalty)
    return high

def quote(n,k,r):
    b=n-k
    return min(r,2*b,max((r+b+1)//2,3*r//2+b-k))

def census(n,k):
    store=[(sum(x>0 for x in g),worst(g))for g in partitions(n,k)]
    for r in range(k):
        v=min(ceil[r] for _,ceil in store)
        full=min(ceil[r] for used,ceil in store if used==k)
        good=[occupied for occupied,ceil in store if ceil[r]==v]
        assert v==quote(n,k,r)
        yield 0,n,k,r,0,v,full,min(good),max(good),len(good),len(store)

def eleven():
    # For each fixed event, price the six returning destinations.
    # Record *every* optimal choice of the unused seventh label.
    for rank,g in enumerate(partitions(11,7)):
        case=0
        for a in product(*(range(v+1)for v in g)):
            if sum(a)!=6:continue
            costs=[x-y+int(y==0)for x,y in zip(g,a)]
            expensive=max(costs)
            freeing=sum(1<<i for i,w in enumerate(costs)if w==expensive)
            yield 1,rank,case,0,0,*g,*a,sum(costs)-expensive,freeing
            case+=1

def encode(ys):
    # Two exact base-16 words. Never squeeze 17 digits into a float.
    return tuple(sum(x<<(4*i) for i,x in enumerate(part))for part in (ys[:8],ys[8:]))

def outcome(design,subset):
    e=PAIRS[design]
    old=[max(j//2,j-e)for j in range(17)]
    groups=[[]for _ in range(13)]
    for j,v in enumerate(old):groups[v].append(j)
    which=set(subset)
    stay=[set(g)-which for g in groups]
    back=[set(g)&which for g in groups]
    reserved=sorted(range(13),key=lambda i:(len(stay[i])+int(not back[i]),i))[:8]
    pay=sum(len(stay[i])+int(not back[i])for i in reserved)
    slots=set(reserved)
    singles=min(set(range(13))-slots)
    assigned=[None]*17
    free=slots.copy()
    for i in slots:
        if back[i]:
            assigned[min(back[i])]=i
            free.remove(i)
    fill=iter(sorted(free))
    for j,i in enumerate(old):
        if j in which:
            if assigned[j] is None:assigned[j]=next(fill)
        else:assigned[j]=singles if i in slots else i
    changed=sum(1<<j for j,(u,v)in enumerate(zip(old,assigned))if u!=v)
    assert changed.bit_count()==pay
    reports=list(range(17))+list(subset)
    read=[assigned[j]for j in reports]
    # Test every unordered pair of distinct physical slips. The lookup
    # is symmetric. All reports received after revision use the new labels.
    assert all(((read[i]==read[j] and read[i] in slots)==(reports[i]==reports[j]))
               for i in range(25)for j in range(i))
    return (2,design,sum(1<<j for j in subset),0,0,pay,changed,
            sum(1<<i for i in slots),*encode(assigned))

def histogram(g):
    # Group equal-sized labels. For each occupancy, count physical subsets,
    # restoring labels and the individual returners within each label.
    pieces=[]
    for size,num in Counter(g).items():
        patterns=[]
        for arr in combinations_with_replacement(range(size+1),num):
            if sum(arr)>8:continue
            mult=math.factorial(num)
            for n in Counter(arr).values():mult//=math.factorial(n)
            costs=tuple(size-y+int(y==0)for y in arr)
            patterns.append((sum(arr),mult*math.prod(math.comb(size,y)for y in arr),costs))
        pieces.append(patterns)
    hist=[0]*18
    for combo in product(*pieces):
        if sum(r for r,_,_ in combo)!=8:continue
        price=sum(sorted(x for _,_,costs in combo for x in costs)[:8])
        hist[price]+=math.prod(m for _,m,_ in combo)
    assert sum(hist)==math.comb(17,8)
    return hist

def build():
    for n in range(1,18):
        for k in range(1,n+1):yield from census(n,k)
    yield from eleven()
    for design in range(len(PAIRS)):
        for group in combinations(range(17),8):yield outcome(design,group)

    for j,g in enumerate(partitions(17,13)):
        yield 3,j,0,0,0,*g,*histogram(g)

def control(rows):
    for f,h in json.loads((K/'origin/pins.json').read_bytes())['inside'].items():
        assert sha((K/f).read_bytes())==h,f
    assert stream(rows)==(K/'results/rows.txt').read_bytes()
    assert Counter(r[0]for r in rows)=={0:969,1:1700,2:72930,3:290}
    summary={(x[1],x[2],x[3]):x[5:] for x in rows if x[0]==0}
    assert summary[17,13,8][:5]==(6,8,11,11,1)
    assert summary[11,7,6][0]==6
    sample=Counter()
    for row in rows:
        if row[0]==1:sample[row[1]]=max(sample[row[1]],row[-2])
    assert len(sample)==49 and min(sample.values())==6
    old=lambda n,k,r:min(r,2*(n-k),(r+n-k+1)//2)
    errors=[key for key,v in summary.items()if old(*key)!=v[0]]
    assert errors[0]==(11,7,6)
    print('REJECT missing cap term, settings',len(errors),'first',errors[0],'formerly 5, now 6')
    print('PASS all 969 settings through n=17. All 49 partitions and 1700 return profiles at 11,7,6.')
    for design,e in enumerate(PAIRS):
        batch=[x for x in rows if x[:2]==(2,design)]
        hist=Counter(x[5]for x in batch)
        assert len(batch)==len({x[2]for x in batch})==math.comb(17,8)
        assert max(hist)==12-e
        print('Pairs',e,'changes and counts',sorted(hist.items()))
        spec=tuple([2]*e+[1]*(17-2*e)+[0]*(e-4))
        assert next(x[18:] for x in rows if x[0]==3 and x[5:18]==spec)==tuple(hist[i]for i in range(18))
    allCosts=[]
    for z in rows:
        if z[0]!=3:continue
        curve=z[18:]
        assert sum(curve)==24310
        allCosts.append((max(i for i,c in enumerate(curve)if c),sum(i*c for i,c in enumerate(curve)),z[1]))
    efficient=[a for a in allCosts if not any(x<=a[0] and y<=a[1] and (x,y)!=a[:2]for x,y,_ in allCosts)]
    assert efficient==[(6,108320,287),(7,95980,288),(8,91520,289)]
    print('PASS 72930 repaired registers, 300 distinct-slip comparisons apiece')
    print('PASS all 290 layouts. Undominated (maximum, total changes, rank)',efficient)

spec=dict(run='Room A · #001 × #017 · Two spare labels',date='27 Dec 2026',
 question='If eight tests return together, is using all thirteen labels on the original seventeen slips the cheapest way to prepare?',
 scope='One old slip per test. Exactly r distinct tests gain one slip each, with 0 ≤ r < K ≤ n. One common alphabet before and after. All old versions replaced. Count only changed old labels.',
 python='Price the worst event using thresholds on group counts. Sort fixed-event charges. Assign labels and check every pair of distinct slips.',
 rust='Generate return patterns by splitting integer partitions. Maximize preserved reports by choosing label roles. Rebuild changed positions by matching available labels to returning tests.',
 shared='Both know the returning identities before changes, allow a new lookup, and compare distinct slips only. They use the same deterministic tie rule for the three seventeen-test registers.',
 finding='Six pairs, five singletons and two spare labels cap the damage at six. Filling all thirteen costs at least eight in the worst case but can give a lower mean.',
 breakdown='969 price settings, 1700 event profiles at 11 tests and 72930 repairs, with full histograms for 290 starts under equally likely eight-test returns. Both readers also record the labels used and which old reports changed.',
 limits='The calculations stop at 17 tests. The price proofs cover arbitrary admissible counts. Means here assume all eight-test subsets are equally likely. A missing revision or a stale slip changes the comparison problem.',
 receipt='python3 -B check.py · results/Comparison.txt · results/rows.txt')
if __name__=='__main__':run(__file__,spec,build,control,5)
