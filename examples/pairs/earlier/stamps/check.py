"""Start with exact event orders and erase boundaries between adjacent events."""
from itertools import combinations_with_replacement,permutations
from collections import Counter,defaultdict
from compare import run,stream
def code(a):return sum(x*11**i for i,x in enumerate(a))
def before(a,b):return all(x<=y for x,y in zip(a,b))
def score(r,f):return sum(y>=x for x,y in zip(r,f))
def flags(scores):return sum(1<<s for s in set(scores))

def study(n):
    ranks=list(combinations_with_replacement(range(n+1),n))
    matches=list(permutations(range(n)))
    table=[tuple(score(r,p)for p in matches)for r in ranks]
    support=[flags(row) for row in table]
    lower=[{k for k,q in enumerate(ranks)if before(q,r)} for r in ranks]
    upper=[{k for k,q in enumerate(ranks)if before(r,q)} for r in ranks]
    for i,a in enumerate(ranks):
        for j in upper[i]:
            b=ranks[j]
            band=upper[i]&lower[j]
            mask=0
            for k in band:mask|=support[k]
            # Check that each proposed witness is itself feasible under the stated bounds.
            for k in range(n+1):
                if not mask>>k&1:continue
                r=a[:k]+b[k:]
                link=tuple(range(n-k,n))+tuple(range(n-k))
                assert before(a,r) and before(r,b)
                assert all((v<=y)==(z<k)for z,(v,y)in enumerate(zip(r,link)))
            yield 0,n,code(a),code(b),0,len(band),mask,support[i]|support[j]
    # Forget time separators. All ways that give the same two time lists
    # are exactly the legal strict refinements of that one observation.
    views=defaultdict(list)
    for ix,r in enumerate(ranks):
        penalties={j+q for j,q in enumerate(r)}
        for cuts in range(1<<max(0,2*n-1)):
            p=[];e=[];t=0
            for j in range(2*n):
                (p if j in penalties else e).append(t)
                t+=cuts>>j&1
            views[tuple(p),tuple(e)].append(ix)
    for (p,e),family in views.items():
        # The same permutation must be used throughout a fixed-link question.
        hist=Counter()
        for column in zip(*(table[ix]for ix in family)):
            hist[flags(column)]+=1
        mask=0
        for values in hist:mask|=values
        endpoint=0
        for ix in family:
            r=ranks[ix]
            if all(not (sum(x<t for x in e)<a<sum(x<=t for x in e)) for t,a in zip(p,r)):
                # A bucket is atomic only if ALL its penalties are on the same side.
                if all(p[j]!=p[j-1] or r[j]==r[j-1] for j in range(1,n)):
                    endpoint|=support[ix]
        yield 1,n,code(p),code(e),0,len(family),mask,endpoint
        for values,count in hist.items():
            yield 2,n,code(p),code(e),values,count
def build():
    for n in range(6):yield from study(n)
def control(rows):
    bands=Counter();clocks=Counter();hist=Counter()
    different=Counter();gapped=Counter()
    for kind,n,p,e,k,*data in rows:
        if kind==2:
            assert k and k&(k+(k&-k))==0
            hist[n]+=data[0]
            continue
        size,all_answers,restricted=data
        assert size>0 and all_answers and restricted and restricted&all_answers==restricted
        assert all_answers&(all_answers+(all_answers&-all_answers))==0
        if kind==0:
            bands[n]+=1;different[n]+=int(all_answers!=restricted)
            if p==e:assert size==1
        else:
            clocks[n]+=1;gapped[n]+=int(all_answers!=restricted)
            # Independent control against the oversized-bucket rule.
            stamps=lambda value:Counter(value//11**i%11 for i in range(n))
            pcount,ecount=stamps(p),stamps(e)
            earlier_p=earlier_e=0
            missing=0
            for t in sorted(pcount.keys()|ecount.keys()):
                x,y=pcount[t],ecount[t]
                if x+y>=n+2:
                    assert missing==0
                    delta=earlier_p-earlier_e
                    missing=flags(range(n+delta-y+1,delta+x))
                    assert missing.bit_count()==x+y-n-1
                earlier_p+=x;earlier_e+=y
            assert all_answers^restricted==missing
    assert sum(gapped.values())==128
    print('PASS missing-count rule. A hole occurs exactly when one timestamp contains at least n+2 events.')
    print('Rank bands per n',sorted(bands.items()))
    print('Clock patterns per n',sorted(clocks.items()))
    print('Pairings with clock patterns',sorted(hist.items()))
    print('Extreme ranks miss answers',sum(different.values()),'atomic clocks miss answers',sum(gapped.values()))
    assert sum(bands.values())==21367 and sum(different.values())==1026
    assert [clocks[i] for i in range(6)]==[1,3,26,252,2568,26928]
    assert (1,2,0,0,0,6,7,5)in rows and (2,2,0,0,7,2)in rows
    assert (1,0,0,0,0,1,1,1)in rows and (2,0,0,0,1,1)in rows
    print('REJECT treating the two atomic orders as all refinements of one timestamp. At n=2 only interleaving gives 1.')
    print('PASS empty log and the two fixed links on the all-tied two-case log.')

spec=dict(run='Room A · #154 · Between timestamps',date='28 Dec 2026',
 question='If several events share a timestamp, which counts of penalties before their own explanation are possible?',
 scope='One explanation and one penalty per case, all matchings, all sorted rank bounds and all clock bucket patterns through five pairs. Includes the empty log.',
 python='Start from strict words and actual permutations. Remove boundaries to create the timestamps. Collect attainable counts under every refinement and separately with each matching fixed.',
 rust='Generate clock buckets by size. Apply the inequalities near each penalty, count sorted ranks by prefix sums, and use a subset table for the two endpoints with a fixed matching.',
 shared='The same timestamp rules, base-11 encoding and labels for each type. Both methods compare whole sets of attainable counts, not only their extremes.',
 finding='Keeping the two event types in blocks inside each timestamp can skip an integer. A gap appears exactly when a single bucket contains at least n+2 of the 2n events.',
 breakdown='Rank refinements, interleaved and blockwise masks and the full distribution of fixed-link intervals. Every chronological pattern, including all tied, through n=5.',
 limits='No inference about real-world fault. Unknown order inside a clock bucket differs from treating equal times as genuinely simultaneous. The finite histogram is a computational result.',
 receipt='python3 -B check.py · results/Comparison.txt · results/rows.txt')
if __name__=='__main__':run(__file__,spec,build,control,5)
