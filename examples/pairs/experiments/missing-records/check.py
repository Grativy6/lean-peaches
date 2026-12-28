"""Room A. Generate possible reports from a true slip and test every pair
by symmetry. Run actual test plans by keeping the last two distinct IDs."""
from collections import Counter
from itertools import product, combinations, combinations_with_replacement
from math import comb
from compare import run,stream

def receipts():
    # Three episodes, two binary replies each. A visible missing episode
    # differs from a surviving episode with both replies blank.
    options=[(1,0,0,0,1,0,0)]
    for a,b in product((0,1,2),repeat=2):  # 2 is a blank
        visible=(a<2)+2*(b<2)
        value=(a==1)+2*(b==1)
        options.append((0,visible,value,0,0,value.bit_count(),2-visible.bit_count()))
        options.append((0,visible,value,1,0,0,0))
    allowed={q:set() for q in product(range(2),range(2),range(3),range(3))}
    for decoded in product(options,repeat=3):
        lost,mask,bits,u,w,t,e=zip(*decoded)
        slip=tuple(sum(x<<(i*width) for i,x in enumerate(vals))for width,vals in ((1,lost),(2,mask),(2,bits)))
        for q in product(range(sum(u),2),range(sum(w),2),range(sum(t),3),range(sum(e),3)):
            allowed[q].add(slip)
    for (u,w,t,e),slips in allowed.items():
        for alt in range(64):
            # XOR flips only recorded bits, preserves both types of blank.
            common=sum((lost,mask,bits^(alt&mask))in slips for lost,mask,bits in slips)
            prof=sorted(((alt>>j)&3).bit_count()for j in (0,2,4))
            residual=sum(prof[:3-2*u-w])
            assert bool(common)==(residual<=2*t+e)
            yield 0,alt,2*u+w,t,e,len(slips),common,residual

def profiles():
    for counts in combinations_with_replacement(range(7),6):
        code=sum(x*7**i for i,x in enumerate(counts))
        for s in range(6):
            yield 1,code,s,0,0,sum(counts),sum(counts[:6-s]),counts[5-s]

def paths(n):
    # Assign every unordered pair to a path and a position before
    # concatenating. Resolve the orientation by the parity of the position.
    k=n//2
    plans=[[-1]*(2*k) for _ in range(k)]
    for x,y in combinations(range(2*k),2):
        mid=(x+y+1)//2
        i=mid%k
        t=y-x-1 if mid<k else 2*k-y+x-1
        a,b=(x,y) if (t%2==1)==(mid<k) else (y,x)
        assert plans[i][t] in (-1,a) and plans[i][t+1]in (-1,b)
        plans[i][t:t+2]=a,b
    if n%2:
        last=[plans[0][1]]
        for i,p in enumerate(plans):
            assert last[-1]==p[1]
            last.append(p[0])
            plans[i]=p[1:]+[2*k,p[0]]
        plans.append(last)
    assert all(min(p)>=0 and len(set(p))==len(p)for p in plans)
    return plans

def twice(n):
    offsets=[(j//2 if j%2==0 else -(j+1)//2) for j in range(n)]
    return [[(i+x)%n for x in offsets]for i in range(n)]

def layers(n,p):
    return twice(n)*(p//2)+(paths(n) if p%2 else [])

def mixed(n,s,extra):
    if extra==n:return layers(n,s+3)
    out=layers(n,s+1)
    more=twice(n)
    if n%2 and s%2==0:
        # Fill half an episode. Reserve the added chain as a prefix
        # of the one path we won't use from the doubled layer.
        k=n//2
        out[-1].extend([*range(k,2*k-1),2*k])
        rename=dict(zip(more[0],[*out[-1][k:],*out[-1][:k]]))
        more=[[rename[z] for z in row]for row in more[1:]]
    return out+more[:extra]

def measure(n,s,d,paths,carry=False):
    edge=lambda x,y:(min(x,y),max(x,y))
    opened=Counter(edge(x,y)for p in paths for x,y in zip(p,p[1:]))
    assert len(opened)==comb(n,2)
    totals={}
    for a,p in opened.items():
        assert s<p<=s+d
        totals[a]=d+s*((d+p-s-1)//(p-s))
    copies=Counter()
    profiles={(x,y):[] for x in range(n)for y in range(n)if x!=y}
    offers=moment=0
    for row,path in enumerate(paths,1):
        assert len(path)==len(set(path))
        word=path[:1]
        for x,y in zip(path,path[1:]):
            a=edge(x,y);p=opened[a]
            repeat=totals[a]//p+(copies[a]<totals[a]%p)
            copies[a]+=1
            assert repeat>=1
            word.extend([y,y,x,x]*repeat+[y])
        offers+=len(word)
        recency=[]; hot=False; taps=Counter()
        for pos,z in enumerate(word,1):
            assert 0<=z<n
            hit=-1
            if z in recency:
                assert z in recency[-2:]
                if hot and z!=recency[-1]:
                    tap=(z,recency[-1]);taps[tap]+=1
                    hit=z*n+recency[-1]
            hot=bool(recency and z==recency[-1])
            if z in recency:recency.remove(z)
            recency.append(z)
            moment+=row*pos*(1+z)
            if carry:yield 4,n,len(paths),row,pos,z,hit,len(word)
        for key,r in taps.items():profiles[key].append(r)
    least=10**9
    for arc,counts in profiles.items():
        a=edge(*arc)
        assert sum(counts)==totals[a] and len(counts)==opened[a]
        least=min(least,sum(sorted(counts,reverse=True)[s:]))
    assert least>=d and offers==len(paths)+sum(opened.values())+4*sum(totals.values())
    return offers,moment,least

def build():
    yield from receipts()
    yield from profiles()
    for n in range(2,20):
        for s in range(5):
            for d in range(1,10):
                for p in range(s+1,s+d+1):
                    seq=layers(n,p)
                    assert len(seq)==(n*p+1)//2
                    result=yield from measure(n,s,d,seq)
                    yield 2,n,s,d,p,*result
            if not s:continue
            for q in range(n+1):
                seq=mixed(n,s,q)
                m=len(seq);c=comb(n,2)
                assert m==(n*(s+1)+1)//2+q
                result=yield from measure(n,s,3,seq,n==17 and s==1)
                spare=min(2*c,(n-1)*m-(s+1)*c)
                assert result[0]==m+13*(s+1)*c-(4*s-1)*spare
                yield 3,n,s,3,m,*result

def control(rows):
    tally=Counter(x[0] for x in rows)
    assert tally[0]==2304 and tally[1]==5544 and tally[2]==4050 and tally[3]==828
    missing={(r[2],r[3],r[4]):r[5]for r in rows if r[:2]==(2,17)}
    best=lambda s,d:min((missing[s,d,p],p) for p in range(s+1,s+d+1))
    assert [best(*key)for key in [(0,1),(0,2),(1,1),(1,3),(1,9)]]==[
        (689,1),(1233,1),(1377,2),(2754,4),(6851,6)]
    costs=[r[5]for r in rows if r[:3]==(3,17,1)]
    assert costs==[4352-47*q for q in range(17,35)]
    assert sum(costs)==tally[4]
    assert sum(r[6] for r in rows if r[:5]==(0,63,1,1,0))==0
    print('PASS by type',sorted(tally.items()))
    print('PASS exact common-report counts for 64 binary differences times 36 budgets')
    print('PASS plans at 2..19 IDs. Costs at 17 through 34 starts',costs)
    print('PASS 17 IDs, s=1 d=9, minimum (offers, visits)',best(1,9))
    print('REJECT 4+2. Lose four and leave two replies split. ACCEPT 3+3.')
    assert sum(sorted([4,2])[:-1])<3<=sum(sorted([3,3])[:-1])

spec=dict(run='Room A · #021 × #007 · Missing records',date='28 Dec 2026',
 question='If one entire record disappears and a surviving answer can be wrong, what does one more start buy?',
 scope='Legal fixed inputs, fixed switches, aligned replies. Three two-bit records for literal reports. Plans use 2 to 19 IDs, s from 0 to 4 and d from 1 to 9. The mixed frontier uses d=3, s positive.',
 python='Generate possible damage on all-zero slips and translate visible replies. Build paths by midpoints and offsets. Inspect legal recency and remove the largest episode counts.',
 rust='Read every printed slip independently against both possible sources. Test caps. Run two numbered machines, one keeping and one forgetting, to locate each disagreement.',
 shared='Same labelled replies, budgets across surviving rows, layers, order, and cost model. Different tests of where the switches are read. Neither side prices a lost input.',
 finding='With 17 IDs and a missing record plus a wrong answer, each extra start saves 47 offers from start 17 through start 34. The global minimum is 2754. Two plans with 28 offers can have opposite guarantees.',
 breakdown='Exact overlap counts, six-bucket profiles, uniform plans, partial-layer plans and each offer on the 17-name frontier.',
 limits='The counts prove agreement only on the recorded cases. The general argument uses a separate construction and checked lower bounds. No episode length limit or change of policy.',
 receipt='python3 -B check.py · results/Comparison.txt · results/rows.txt')
if __name__=='__main__':run(__file__,spec,build,control,5)
