"""Enumerate actual binary stall ledgers. Read the books directly."""
from collections import Counter
from itertools import product
from functools import cache
from compare import run,stream

def machine(n):
    worlds={}
    for book in product((0,1),repeat=n):
        faults=[i for i,sale in enumerate(book)if sale+book[(i+1)%n]!=1]
        if len(faults)!=1:continue
        j=faults[0]
        slot=book[j]*n+j
        assert slot not in worlds
        worlds[slot]=sum(v<<i for i,v in enumerate(book))
    assert len(worlds)==2*n
    lectures=[sum(1<<index for index,book in worlds.items()if book>>i&1)for i in range(n)]
    full=(1<<n)-1
    @cache
    def depth(pool,amount):
        if pool.bit_count()<=1 or amount and (not pool&full or not pool>>n):return 0
        return 1+min(max(depth(pool&t,amount),depth(pool&~t,amount))
                     for t in lectures if pool&t and pool&~t)
    subsets=sorted(range(1<<n),key=int.bit_count)
    @cache
    def hit(diffs):
        return next(q.bit_count() for q in subsets if all(d&q for d in diffs))
    def fixed(pool,amount):
        ids=[i for i in worlds if pool>>i&1]
        return hit(frozenset(worlds[i]^worlds[j]for i in ids for j in ids if i<j and
                             (not amount or (i<n)!=(j<n))))
    def first(pool,t,amount):
        return 1+max(depth(pool&t,amount),depth(pool&~t,amount))
    for mask in range(1,full+1):
        pair=mask|(mask<<n)
        private=all((mask&t)and(mask&~t)for t in lectures)
        high=mask<<n
        assert fixed(mask,False)==fixed(high,False) and depth(mask,False)==depth(high,False)
        yield (0,n,mask,0,int(private),fixed(pair,True),depth(pair,True),
               fixed(pair,False),depth(pair,False),fixed(mask,False),depth(mask,False))
        for i,t in enumerate(lectures):
            yield 1,n,mask,i,(mask&t).bit_count(),first(pair,t,True),first(mask,t,False)
    if n<=7:
        for pool in range(1,1<<(2*n)):
            yield 2,n,pool&full,pool>>n,fixed(pool,True),depth(pool,True)
    hit.cache_clear()
    depth.cache_clear()

def build():
    for n in (1,3,5,7,9,11):yield from machine(n)

def control(rows):
    hist=Counter(row[0]for row in rows)
    index={row[:4]:row[4:]for row in rows}
    for n in range(1,12,2):
        full=(1<<n)-1
        row=index[0,n,full,0]
        assert row[1:3]==(n,(2*n-1).bit_length())
        if n>1:assert row[0]
        for m in range(1,full+1):
            r=index[0,n,m,0]
            assert bool(r[0])==(r[2]>1)
            if n<=7:assert index[2,n,m,m]==r[1:3]
    example=[index[0,9,m,0] for m in (341,87,31)]
    assert [e[1:3] for e in example]==[(1,1),(3,3),(5,4)]
    assert index[2,3,7,7]==(3,3)
    assert index[2,3,5,2]==(2,2)
    assert index[0,3,7,0][-2:]==(2,2)
    assert index[0,3,3,0][0]==0 # ending and opening runs merge
    for (t,n,x,y),v in index.items():
        if t==2 and x and y:
            assert (v[1]>1)==bool(index[0,n,x|y,0][0])
            if x&y and y.bit_count()==1:assert v[0]<=2
    changed=sum(1 for t,n,a,b,*r in rows if t==2 and a and b and tuple(r)!=index[0,n,a|b,0][1:3])
    print('PASS cases',sorted(hist.items()),'and all fixed versus adaptive cross-checks')
    print('REJECT counting candidates alone on nine stalls. Three five-sign masks',example)
    print('REJECT using the union when the amounts have different supports. Three stalls, both prices fall from 3 to 2.')
    print('Different price on',changed,'asymmetric cases admitting both amounts.')
    print('PASS full ring, singleton and wrap controls')
spec=dict(run='Odd gaps · Room A · #166 and #167',date='28 Dec 2026',
 question='How many books does Jo need after learning where a sign might be wrong?',
 scope='Odd ring, one wrong adjacent sum, binary sales, exact single-book queries. First compare location sets admitting either repair everywhere. Then let the two repairs have separate supports.',
 python='Enumerate binary ledgers and choose the ones with a single equal pair. Compare actual book answers. Try all fixed panels by size and minimize adaptive depth on subsets of actual worlds.',
 rust='Count odd circular gaps, match adjacent locations, walk from each possible starting book and cover the threshold intervals that separate opposite amounts.',
 shared='Same cyclic order, candidate sets and deterministic binary probes. A report is specified by the remaining possibilities. Both implementations were made in Room A.',
 finding='With both amounts allowed at every location, five candidates on nine stalls can cost one, three or four adaptive reads. Announcing the amount changes the goal to finding the location.',
 breakdown='All nonempty location sets at odd sizes through eleven. All first books for those sets. Every nonempty subset of complete ledgers at odd sizes through seven.',
 limits='The adaptive and fixed prices for the shared support and the adaptive price after announcement have paired proofs. The two-support and fixed known-amount arguments have written derivations and finite comparisons.',
 receipt='python3 -B check.py · results/Comparison.txt · results/rows.txt')
if __name__=='__main__':run(__file__,spec,build,control,4)
