"""Compare complete families including nonminimal cards. One-based drawers."""
from itertools import combinations, product
from collections import Counter
from math import comb
from functools import reduce
from operator import and_

def window(lo,hi):return ((1<<(hi-lo+1))-1)<<(lo-1)
def mask(n,k):return [m for m in range(1<<n) if m.bit_count()<=k]
def show(m):return [i+1 for i in range(m.bit_length()) if m>>i&1]

def blocks(parts):
    e=[];j=1
    for width in parts:
        e.extend((x,x+1) for x in range(j,j+width-1));j+=width
    return e

def list_cards(k,parts):
    n=sum(parts)
    lamps=[window(*a) for a in blocks(parts)]
    cards=[c for c in mask(n,k) if all(c&w for w in lamps)]
    assert all(x&y for x,y in combinations(cards,2))
    assert reduce(and_,cards)==0
    return cards

def table():
    for k in range(4,9):
        rows=[]
        for label,parts in [('key',[3,3,3]+[2]*(k-4)),('other',[3,3,5]+[2]*(k-5))]:
            if label=='other' and k==4:continue
            c=list_cards(k,parts)
            sizes=Counter(x.bit_count() for x in c);rows.append(len(c))
            print(label,k,parts,'by size',dict(sizes),'total',len(c),'pairs',comb(len(c),2))
            if k==5:
                print('All cards',list(map(show,c)))
                if label=='key':assert sum(1<<(i-1) for i in [2,5,8,10,11]) in c
        assert rows[0]==[10,21,44,92,192][k-4]
        if k>=5:assert rows[1]!=rows[0]

def antichains(n):
    # Every row has strictly increasing left AND right endpoints after
    # dropping repeated lamps and intervals containing a smaller lit one.
    k=(n-1)//2
    cards=mask(n,k)
    full=sum(1<<m for m in cards)
    hit={(l,r):sum(1<<m for m in cards if m&window(l,r)) for l in range(1,n) for r in range(l+1,n+1)}
    avoid=[full^sum(1<<m for m in cards if m>>j&1) for j in range(n)]
    no={m:sum(1<<t for t in cards if not m&t) for m in cards}
    def generate(l,r,family,lamps):
        yield family,lamps
        for a in range(l,n):
            for b in range(max(a+1,r),n+1):
                yield from generate(a+1,b+1,family&hit[a,b],lamps+[(a,b)])
    banks=0;good=Counter()
    for family,lamps in generate(1,2,full,[]):
        banks+=1
        if not lamps or not all(family&v for v in avoid):continue
        left=family
        while left:
            m=(left&-left).bit_length()-1
            if family&no[m]:break
            left&=left-1
        else:
            assert all(r==l+1 for l,r in lamps)
            edges={a for a,b in lamps};parts=[1]
            for j in range(1,n):
                if j in edges:parts[-1]+=1
                else:parts.append(1)
            assert min(parts)>=2
            good[tuple(sorted(parts)),family.bit_count()]+=1
    print('All antichains including empty',n,banks,'winning block lengths and counts',good)
    assert banks==comb(2*n,n)//(n+1)
    return good

def lamp_minima():
    bs=[(i,j) for i in range(1,7) for j in range(i,7)]
    view=[window(a,b) for a,b in bs]
    def cells(bank,k):
        out={}
        for m in mask(6,k):
            code=tuple(int(bool(m&w)) for w in bank)
            out.setdefault(code,[]).append(m)
        return out
    for k in (1,2):
        cards=cells([window(*v) for v in [(1,4),(2,5),(3,6),(4,6)]],k)[1,1,1,1]
        print('All lamps lit, k',k,list(map(show,cards)),'forced',show(reduce(and_,cards)))
    for k,one in [(1,False),(2,True),(2,False)]:
        tried=0;best=None
        for count in range(7):
            for picks in combinations(range(len(view)),count):
                tried+=1
                for row in cells([view[i] for i in picks],k).values():
                    if row!=[0] and (not reduce(and_,row) if one else len(row)>1):break
                else:
                    best=[bs[i] for i in picks];break
            if best is not None:break
        print('k',k,'one stamp' if one else 'all addresses','first size',len(best),'banks visited',tried,'example',best)

if __name__=='__main__':
    table()
    assert antichains(9)=={((3,3,3),10):1}
    assert antichains(11)=={((2,3,3,3),21):4,((3,3,5),13):3}
    lamp_minima()
