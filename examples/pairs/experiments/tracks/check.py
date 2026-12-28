"""Read pairs of actual switch settings and search literal response trees.
The fixed-price search does not use the path rule or its distance labels."""
from functools import cache
from collections import Counter
from itertools import combinations
from math import inf
from compare import run,stream

def edges(n):return list(combinations(range(n+1),2))
def fee(span,scheme):
    i,j=span
    return 1 if not scheme else 1+(j-i-3)**2

def values(n,sections):
    out=[]
    for bits in range(1<<n):
        line=[(bits>>i)&1 for i in range(n)]
        out.append([sum(line[i:j])for i,j in sections])
    return out

def minimal(n,cells,mod):
    # One pair of opposite verdicts defeats every subset of the columns
    # on which it agrees. Propagate these defeats down the subset lattice.
    width=len(cells[0])
    bad=bytearray(1<<width)
    for x,y in combinations(range(1<<n),2):
        if (x.bit_count()-y.bit_count())%2==0:continue
        agree=sum(1<<i for i,(s,t)in enumerate(zip(cells[x],cells[y]))if (s-t)%mod==0)
        bad[agree]=1
    for i in range(width):
        bit=1<<i
        for k in range(1<<width):
            if k&bit and bad[k]:bad[k^bit]=1
    return [k for k,b in enumerate(bad)if not b and all(
            bad[k^(1<<i)]for i in range(width)if k>>i&1)]

def table(cells,j,read):
    groups={}
    for bits,row in enumerate(cells):
        z=read(row[j])
        groups[z]=groups.get(z,0)|(1<<bits)
    return tuple(sorted(groups.values()))

def tree(n,questions):
    odd=sum(1<<x for x in range(1<<n)if x.bit_count()%2)
    @cache
    def best(w):
        if not w&odd or not w&~odd:return 0
        amount=inf
        for weight,blocks in questions:
            if weight>=amount:continue
            live=[w&part for part in blocks if w&part]
            if len(live)<2:continue
            trial=0
            for part in live:
                trial=max(trial,best(part))
                if trial+weight>=amount:break
            amount=min(amount,trial+weight)
        return amount
    p=best((1<<(1<<n))-1)
    return -1 if p==inf else p

def fixedPrices(masks,weights):
    return [(sum(p for i,p in enumerate(weights)if mask>>i&1),mask)for mask in masks]

def optimum(costs,asked):
    best=inf;ways=pick=0
    for c,x in costs:
        if x&asked!=x:continue
        if c<best:best,ways,pick=c,1,x
        elif c==best:ways+=1;pick=min(x,pick)
    return (-1 if best==inf else best,ways,pick)

def checkLayers(n,sections,weights,cells,offered,price):
    # Compute capped labels by repeated relaxation and test rival settings.
    top=sum(weights)+1
    tags=[0]+[top]*n
    for _ in range(n):
        for j in offered:
            x,y=sections[j];c=weights[j]
            tags[x]=min(tags[x],tags[y]+c)
            tags[y]=min(tags[y],tags[x]+c)
    assert tags[n]==(top if price<0 else price)
    if price<0:tags=[int(x==top) for x in tags]
    else:tags=[min(x,price)for x in tags]
    switches=[int(a>b)for a,b in zip(tags,tags[1:])]
    base=sum(t<<j for j,t in enumerate(switches))
    tally=Counter()
    for k in range(tags[n]):
        up=[int(x>k) for x in tags]
        other=[x+up[i+1]-up[i] for i,x in enumerate(switches)]
        assert set(other)<={0,1} and sum(other)==sum(switches)+1
        rival=sum(t<<j for j,t in enumerate(other))
        changed=[j for j in offered if cells[base][j]!=cells[rival][j]]
        tally.update(changed)
        if price<0:assert not changed
        yield k,base,rival,sum(1<<j for j in changed)
    assert all(tally[j]<=weights[j] for j in offered)

def portfolios(n):
    spans=edges(n)
    cells=values(n,spans)
    p=minimal(n,cells,2)
    q=minimal(n,cells,n+1)
    assert p==q
    groups=[(table(cells,i,lambda x:x),table(cells,i,lambda x:x%2))for i in range(len(spans))]
    for scheme in [0,1]:
        weights=[fee(s,scheme)for s in spans]
        costs=fixedPrices(p,weights)
        for mask in range(1<<len(spans)):
            t=optimum(costs,mask)
            yield 0,n,scheme,mask,0,*t
            offered=[j for j in range(len(spans))if mask>>j&1]
            got=[tree(n,[(weights[j],groups[j][r])for j in offered]) for r in (0,1)]
            assert got==[t[0],t[0]]
            yield 1,n,scheme,mask,0,*got
            for k,base,other,seen in checkLayers(n,spans,weights,cells,offered,t[0]):
                yield 2,n,scheme,mask,k,base,other,seen

def build():
    for n in range(6):yield from portfolios(n)
    for n in range(1,7):
        asked=edges(n);cols=values(n,asked)
        OR=[(1,table(cols,j,lambda x:int(x>0)))for j in range(len(asked))]
        thresholds=[(1,table(cols,asked.index((0,n)),lambda x:int(x>=k)))for k in range(1,n+1)]
        yield 3,n,0,0,0,tree(n,OR),tree(n,thresholds),tree(n,OR+thresholds)
    spans=[(0,3),(1,5),(1,3),(0,5)]
    cols=values(5,spans)
    for x in range(11):
        for y in range(11):
            prices=[1,1,x,y]
            obs=[tree(5,[(c,table(cols,j,lambda v:v%m))for j,c in enumerate(prices)if c])
                     for m in (6,2)]
            yield 4,5,x,y,0,*obs
    for n in range(18):
        # Literal swaps and upper track return versus a calculated count.
        buckets=Counter()
        for x in range(1<<n):
            k=x.bit_count()
            lo,hi,steps=0,n,0
            while lo<hi:
                v=(lo+hi+1)//2
                if k>=v:lo=v
                else:hi=v-1
                steps+=1
            assert lo==k
            buckets[k]+=1
        for k in range(n+1):
            lo,hi,steps=0,n,0
            while lo<hi:
                v=(lo+hi+1)//2
                if k>=v:lo=v
                else:hi=v-1
                steps+=1
            yield 5,n,k,0,0,buckets[k],k%2,steps

def control(rows):
    tally=Counter(x[0]for x in rows)
    assert tally[0]==67734 and tally[1]==67734 and tally[3]==6 and tally[4]==121
    print('PASS types',sorted(tally.items()))
    for scheme in (0,1):
        costs=Counter(r[5] for r in rows if r[:3]==(0,5,scheme))
        print('Five switches. Tariff',scheme,'cost frequencies',sorted(costs.items()))
        assert 0<costs[-1]<32768
    guide=[r[5]for r in rows if r[:2]==(4,5)]
    assert guide[0]==-1 and guide[11+8]==3 and guide[3*11+5]==5
    tab=values(5,[(0,3),(1,5),(1,3)])
    assert tab[4]==[1,1,1] and tab[9]==[1,1,0]
    print('REJECT all switches seen as a proof of destination. 00100 and 10010 both return 1,1.')
    assert sum(r[5]for r in rows if r[:2]==(5,17))==131072
    assert max(r[7]for r in rows if r[:2]==(5,17))==5
    print('PASS all 131072 settings of the 17-switch threshold example, worst five answers')

spec=dict(run='Room A · Gen 1 #025 × #151 · Which track?',date='28 Dec 2026',
 question='Can exact counts or waiting for each answer make a route inspection cheaper than following the endpoint graph?',
 scope='Every full binary setting is possible. Contiguous exact or change sensors cost positive integers. Compare all available interval families through five switches with two tariffs. Test adaptive trees on a separate grid.',
 python='Pair opposite destinations, discard every indistinguishable list, and price remaining fixed sets. Search literal decision trees on the small grid and verify the level rivals by actual replies.',
 rust='Count shortest paths and choose a least mask by distance updates. Use levels to identify the rivals and compute threshold branch sizes recursively.',
 shared='Same switch order, costs, permitted questions and unrestricted settings. A crossing swaps tracks with no junction. All readings are exact.',
 finding='For counts and track changes, both worst-case prices equal the cheapest path between endpoint cuts. At 17 switches whole-count thresholds cost 17 fixed questions or five adaptive. Any-swap questions need every singleton.',
 breakdown='All fixed menus up to five switches, every decision tree optimum and the level rivals on those menus, monotone question controls, weighted examples and whole-count threshold histories through 17.',
 limits='A promised parity or correlations between switches can change the price. A specific answer can reveal more than the worst case guarantees.',
 receipt='python3 -B check.py · results/Comparison.txt · results/rows.txt')
if __name__=='__main__':run(__file__,spec,build,control,5)
