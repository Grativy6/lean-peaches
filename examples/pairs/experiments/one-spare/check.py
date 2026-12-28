"""How far to a shortest order? Use Python 3.11+ with assertions enabled."""
from pathlib import Path
from collections import defaultdict,deque,Counter
from itertools import combinations,permutations
from compare import sha,stream,run
import json,re
K=Path(__file__).resolve().parent
def members(s):
    while s:
        bit=s&-s
        yield bit
        s^=bit
def mask(ids):return sum(1<<(i-1)for i in ids)
FOUR=mask([2,8,9,11])
SIX=mask([2,5,6,10,17,18])
NINE=mask([1,2,3,4,10,13,14,17,18])

def readers():
    # Work from the previous basket's actual paired predictions.
    for line in (K/'origin/rows.txt').read_text().splitlines():
        r=list(map(int,line.split()))
        if r[0]==1 and r[5]<=2:
            pat=sum((r[7+2*q]!=r[8+2*q])<<q for q in range(4))
            yield (*r[1:5],pat)

def supporting(roles,m):
    return [sum(((r>>i)&1)<<j for j,r in enumerate(roles)) for i in range(m)]

def review(order,roles,demand):
    # Simulate a distinct review turn on each actual intermediate list.
    pools=supporting(roles,len(demand))
    def reasons(s,item):
        return sum(1<<j for j,(p,d) in enumerate(zip(pools,demand))
                   if p&item and (s&p).bit_count()==d)
    live=(1<<len(roles))-1
    turns=[0]*len(roles)
    for item in order:
        turns[item.bit_length()-1]=reasons(live,item)
        if not turns[item.bit_length()-1]:live^=item
    final=[reasons(live,1<<i) if live>>i&1 else 0 for i in range(len(roles))]
    return live,turns,final

def quotes():
    rows=(K/'origin/visible.tsv').read_text().splitlines()[1:]
    costs=[list(map(int,line.split('\t')[1:]))for line in rows]
    match=[sum((r[i]==r[0])<<j for j,r in enumerate(costs)) for i in (1,2,3)]
    for cap in range(4):
        roles=[sum(1<<test for test in range(8) if test.bit_count()<=cap and test&v==test)
               for v in match]
        counts=[s.bit_count() for s in supporting(roles,8)]
        for q in range(1,4):
            for code,order in enumerate(permutations([1,2,4])):
                final,now,late=review(order,roles,[min(q,h)for h in counts])
                yield 4,cap,q,code,0,final,*now,*late

def graph(states):
    # For each reduced endpoint, put it in buckets by the items it retains
    # after removing the newcomer. A move can replace one, two or three old
    # rows. Each needs a different formerly tight channel of the single new row.
    index=defaultdict(list)
    for b in states:
        for x in members(b):index[b^x].append((x,b))
    after={a:[] for a in states}
    before={a:[] for a in states}
    for a in states:
        items=list(members(a))
        for count in range(1,4):
            for gone in combinations(items,count):
                for x,b in index.get(a^sum(gone),()):
                    if not (a&x):
                        after[a].append(b)
                        before[b].append(a)
    least=min(s.bit_count()for s in states)
    dist={a:0 for a in states if a.bit_count()==least}
    todo=deque(dist)
    while todo:
        b=todo.popleft()
        for a in before[b]:
            if a in dist:continue
            dist[a]=dist[b]+1
            todo.append(a)
    assert len(states)==len(dist)
    for a in states:
        candidates=[b for b in after[a] if dist[b]+1==dist[a]]
        nex=min(candidates,key=lambda s:(s.bit_count(),s))if dist[a]else a
        assert len(set(after[a]))==len(after[a])
        strict=sum(b.bit_count()<a.bit_count()for b in after[a])
        yield a,len(after[a]),strict,dist[a],nex

def build():
    table=list(readers())
    for j,v in enumerate(table,1):yield 0,j,0,0,0,*v
    roles=[r[-1]for r in table]
    assert len(roles)==21 and max(x.bit_count()for x in roles)==3
    pools=supporting(roles,4)
    full=(1<<len(roles))-1
    histogram=Counter()
    states=[]
    for s in range(full+1):
        tight=0
        low=22
        for p in pools:
            count=(s&p).bit_count()
            if count<low:low=count
            if count==3:tight|=p
        histogram[low,s.bit_count()]+=1
        if low>=3 and not s&~tight:states.append(s)
    for x,total,shrinks,steps,nex in graph(states):
        yield 1,x,0,0,0,*((p&x).bit_count() for p in pools),total,shrinks,steps,nex
    for (d,n),freq in histogram.items():yield 2,d,n,0,0,freq
    allrows=list(members(full))
    orders=[allrows,allrows[::-1]]+[list(members(full^a))+list(members(a))for a in (FOUR,SIX,NINE)]
    for code,order in enumerate(orders):
        final,now,late=review(order,roles,[3]*4)
        for j in range(21):yield 3,code,j+1,0,0,final,now[j],late[j]
    yield from quotes()

def control(rows):
    for f,h in json.loads((K/'origin/pins.json').read_bytes())['inside'].items():
        assert sha((K/f).read_bytes())==h,f
    assert stream(rows)==(K/'results/rows.txt').read_bytes()
    grid=[r[-1] for r in rows if r[0]==0]
    for f in ['lean/Examples.lean','rocq/Examples.v']:
        t=(K/f).read_text()
        a=re.findall(r'meter\s*:?=\s*grid\s*\[([0-9,;]+)\]',t)
        assert len(a)==1 and list(map(int,re.split('[,;]',a[0])))==grid
    g={r[1]:r for r in rows if r[0]==1}
    counts=Counter(s.bit_count()for s in g)
    assert counts=={4:18,5:1470,6:3269,7:567,8:174,9:6}
    assert sum(r[-1]for r in rows if r[0]==2)==1<<21
    assert len([r for r in rows if r[0]==4])==72
    for a,row in g.items():
        n=row[-2]
        assert n==4-len({grid[x.bit_length()-1] for x in members(a)
                         if grid[x.bit_length()-1].bit_count()==3})
        b=row[-1]
        if n:
            assert (b&~a).bit_count()==1 and b.bit_count()<=a.bit_count() and g[b][-2]==n-1
        else:assert a==b and a.bit_count()==4
    assert sum(row[-4] for row in g.values())==191289
    assert all(g[r[-1]][-3] for r in g.values() if r[-2] and not r[-3])
    assert min(r[2]for r in rows if r[0]==2 and r[1]>=8)==12
    assert g[SIX][-3]==0 and g[SIX][-2]==g[NINE][-2]==3
    assert next(r for r in rows if r[:3]==(3,0,15))[-2:]==(2,11)
    # A first vs C first in the earlier three-quote example. Both keep A,B.
    a,c=[next(r for r in rows if r[:4]==(4,2,1,i))for i in (0,4)]
    assert a[5]==c[5]==3 and not a[6]&4 and c[6]&4 and a[9]&4
    print('PASS same 21 patterns in both proof languages. Reduced sets by length',sorted(counts.items()))
    print('Cheapest additions to any four',sorted(Counter(r[-2]for r in g.values()).items()))
    print('Stuck if strictly shrinking',sum(not r[-3]and bool(r[-2]) for r in g.values()))
    print('Edges',sum(r[-4]for r in g.values()),'safe subsets',sum(r[5] for r in rows if r[0]==2 and r[1]>=3))
    print('PASS reading 15 timely mask 2 vs final 11. Quote A needs both items on its first turn.')

spec=dict(run='Room A · #007 × #205 · One spare place',date='27 Dec 2026',
 question='If no single reading can be removed, can one spare place get us to a shortest working order?',
 scope='21 distinct primitive directions, four possible endings, at least three separating readings per ending. One addition before each group of deletions. Keep every intermediate order safe. After each move require no dispensable item and no increase in size.',
 python='Scan every subset using the older prediction table. Find all legal moves by retained subsets. Search backwards from all shortest orders. Simulate review turns in their actual order.',
 rust='Generate the directions and measure the four pairs directly. Grow minimal orders with pruning. Test every ordered pair of endpoints and certify distances by overlap with a shortest order. Reconstruct timely reasons from endings.',
 shared='The same four rivals, direction convention, quotas and one-item changes. Both also test the original three quotes under all six review orders, including a quota variant.',
 finding='Four readings suffice. Some irredundant lists have nine. Every irredundant list reaches four with one spare place and at most three additions.',
 breakdown='5,504 reduced lists. Of those longer than four, 533 cannot shrink on the first move. One same-size move can open a way out.',
 limits='The numerical search concerns 21 distinct slots. The general theorem requires each new target item to miss at most one obligation. A five-item example breaks an unrestricted rule.',
 receipt='python3 -B check.py · results/Comparison.txt · results/rows.txt')
if __name__=='__main__':run(__file__,spec,build,control,5)
