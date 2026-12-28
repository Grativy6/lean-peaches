"""First or repeat, trusting the width-two promise. Python 3.11+, no packages."""
from collections import Counter,deque,defaultdict
from itertools import combinations,product,permutations
from math import comb
from pathlib import Path
import json
from compare import run,sha,stream

K=Path(__file__).resolve().parent
IDS=range(5)
ARCS=list(permutations(IDS,2))
BIT={p:1<<i for i,p in enumerate(ARCS)}
ALL=(1<<20)-1
def merged_shapes(n):
    # A bit selects a pair whose two orders enter a single state.
    edges=list(combinations(range(n),2))
    triangles=[sum(1<<edges.index(e)for e in combinations(t,2)) for t in combinations(range(n),3)]
    for u in range(1<<len(edges)):
        demanded=sum(1<<i for i,v in enumerate(triangles)if u&v)
        closed=sum(1<<i for i,v in enumerate(triangles)if u&v==v)
        raw=1+n*n-u.bit_count()+demanded.bit_count()
        yield 0,n,u,0,0,demanded,closed,raw,raw+int(bool(closed)and n>=4)

def move(state,x,forget):
    # A state is () or (newest,) or (newest,older).
    if not state:return (x,)
    if x!=state[0]:return x,state[0]
    if len(state)==2 and BIT[state[1],x]&forget:return (x,)
    return state

def permitted(history,rank):
    taken=set()
    recently=()
    answers=0
    for j,x in enumerate(history):
        if x in taken and x not in recently:return j+1,answers
        if x not in taken:answers|=1<<j
        taken.add(x)
        recently=((x,)+tuple(i for i in recently if not rank or i!=x))[:2]
    return 0,answers

def misses(history,forget):
    s=()
    seen=set()
    for j,x in enumerate(history):
        if (x in s)!=(x in seen):return j+1
        s=move(s,x,forget)
        seen.add(x)
    return 0

def sample_policies():
    ascending=sum(bit for (x,y),bit in BIT.items()if x<y)
    return sorted({0,ALL,ascending,ALL^ascending,*BIT.values(),*(ALL^v for v in BIT.values())})

def audit(mask,rank):
    # Visit the product of a literal two-offer history window, the true
    # membership set, and the listener. A wrong answer ends the test.
    root=(frozenset(),(),())
    seen={root};todo=deque([root])
    states=set();arrows={}
    while todo:
        past,window,q=todo.popleft()
        states.add(q)
        clocks=[3 if i not in past else 0 for i in IDS]
        for pos,i in reversed(list(enumerate(window))):clocks[i]=2-pos
        key=tuple(clocks),q
        row=[]
        for i in IDS:
            if i in past and i not in window:row.append(0);continue
            if (i in q)!=(i in past):row.append(1);continue
            row.append(2 if i in past else 3)
            suffix=((i,)+tuple(j for j in window if not rank or i!=j))[:2]
            u=(past|{i},suffix,move(q,i,mask))
            if u not in seen:
                seen.add(u)
                todo.append(u)
        assert arrows.setdefault(key,row)==row
    kinds=Counter(v for row in arrows.values()for v in row)
    return len(arrows),len(states),*(kinds[j]for j in range(4))

def build():
    for n in range(7):yield from merged_shapes(n)
    shapes={4:Counter(),6:Counter()}
    for n in range(7):
        for code,word in enumerate(product(IDS,repeat=n)):
            a,t=permitted(word,False)
            b,r=permitted(word,True)
            assert not b or a and a<=b
            # Record all switches that can fail individually on the legal prefix.
            pre=word[:b-1]if b else word
            req=sum(bit for bit in BIT.values()if misses(pre,bit))
            first=misses(pre,ALL)
            assert not misses(word[:a-1] if a else word,ALL)
            if n in shapes and not b:shapes[n][req]+=1
            yield 1,n,code,0,0,a,b,t,r,req,first
    for m in sample_policies():
        for rank in range(2):yield 2,m,rank,0,0,*audit(m,rank)
    for length,stats in shapes.items():
        # At length six two triggers must be a two-cycle. Count failed
        # words by inclusion and exclusion on the twenty directions.
        count=sum(stats.values())
        assert set(k for k in stats if k.bit_count()>=2)==(
            {BIT[x,y]|BIT[y,x]for x,y in ARCS} if length==6 else set())
        prices={sum(v for k,v in stats.items()if k&bit)for bit in BIT.values()}
        assert len(prices)==1
        unit=prices.pop()
        twice=stats[BIT[0,1]|BIT[1,0]]
        assert all(stats[BIT[x,y]|BIT[y,x]]==twice for x,y in ARCS)
        for double in range(11):
            for single in range(11-double):
                d=2*double+single
                how_many=comb(10,double)*comb(10-double,single)*2**single
                failures=unit*d-twice*double
                yield 3,length,d,double,0,how_many,count,failures,unit,twice

def control(rows):
    for f,h in json.loads((K/'origin/pins.json').read_bytes())['inside'].items():
        assert sha((K/f).read_bytes())==h,f
    assert (K/'results/rows.txt').read_bytes()==stream(rows)
    for n in range(7):
        costs=[v[-1]for v in rows if v[:2]==(0,n)]
        assert min(costs)==min(1+n*n,2**n) and costs.count(min(costs))==1
    assert min(v[-2]for v in rows if v[:2]==(0,4))==15
    controls={r[:3]:r[5:]for r in rows if r[0]==2}
    for k in sample_policies():
        for b in [0,1]:
            products,states,out,failed,repeat,new=controls[2,k,b]
            assert products*5==out+failed+repeat+new and states==26
            assert bool(failed)==bool(b and k)
    for n in [4,6]:
        data=[r for r in rows if r[:2]==(3,n)]
        assert sum(r[5]for r in data)==1<<20
        assert sum(r[5]for r in data if not r[7])==1
        print('Length',n,'legal by names',data[0][6],'per switch',data[0][8],
              'both directions',data[0][9])
    words={v[1:3]:v[5:]for v in rows if v[0]==1}
    def lookup(text):
        code=0
        for ch in text:code=code*5+ord(ch)-65
        return words[len(text),code]
    assert lookup('ABBA')[:2]==(4,0)and lookup('ABBA')[-2:]==(BIT[0,1],4)
    assert lookup('ABBAAB')[-2]==BIT[0,1]|BIT[1,0]
    print('PASS record types',sorted(Counter(r[0]for r in rows).items()))
    print('Products (state pairs, listener states, illegal, wrong, repeat, first)')
    for k in [0,1,ALL]:
        print(k,controls[2,k,0],controls[2,k,1])
    print('PASS 44 control policies under both promises and both lengths across 1048576 tables')

spec=dict(run='Room A · #021 · When forgetting is allowed',date='28 Dec 2026',
 question='If the order is guaranteed legal, do all smallest first-or-repeat listeners remember the same things?',
 scope='Two recent offers or two most recent distinct IDs. Merge tests through six IDs. At five IDs check all words through length six, 44 complete products per rule and grouped results over all switch tables.',
 python='Find the triples forced by merged pairs. Follow legal prefixes in a literal window and simulate one forgetting switch at a time. Count table families with binomial weights.',
 rust='Propagate possible last names through short traces. Keep countdowns for each ID. Detect trouble in runs of repeated letters. Try each five-name switch table for the grouped comparison.',
 shared='Both assume ordered public IDs and an externally guaranteed promise. A violation ends responsibility for the output. Grouped counts fix the ID names and ignore only state renaming.',
 finding='At five IDs both jobs need 26 states. Counting turns allows 1048576 smallest tables. Counting distinct names allows one.',
 breakdown='Every possible pair merger through six IDs, 19531 short words, and two legal-input comparisons for each of 44 selected policies.',
 limits='A failed example outside the agreed input promise cannot invalidate a listener. The exact state bound and the classification at five or more IDs have two proof routes.',
 receipt='python3 -B check.py · results/Comparison.txt · results/rows.txt')
if __name__=='__main__':run(__file__,spec,build,control,5)
