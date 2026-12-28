"""Enumerate ledgers, photographs, histories and witnesses, without using the sharp price."""
from functools import cache
from itertools import combinations, product
from collections import Counter
from math import factorial
from compare import run,stream

@cache
def sales(m,s):
    # Use the m+1 entries of a line, including both endpoints. On odd m
    # they agree, so this is also a ring with the closing stall repeated.
    ledgers={}
    for x in product(range(2),repeat=m+1):
        equal=[j for j in range(m)if x[j]==x[j+1]]
        if len(equal)==1 and x[equal[0]]==s:
            assert equal[0] not in ledgers
            ledgers[equal[0]]=x
    assert len(ledgers)==m
    return tuple(ledgers[i]for i in range(m))
@cache
def bits(m,s):
    return [sum(1<<j for j,x in enumerate(sales(m,s))if x[i])for i in range(m+1)]

@cache
def details(m,s,a,p):
    # The first witness mask for each minimum is part of the answer.
    truth=sales(m,s)[a]
    different=[p&(~z if truth[i] else z)for i,z in enumerate(bits(m,s))]
    each=[p&z for z in bits(m,s)]+[p&~z for z in bits(m,s)]
    x=min(different,key=int.bit_count)
    y=min(each,key=int.bit_count)
    return x.bit_count(),y.bit_count(),x,y

def pairs():
    for m in range(7):
        for s in range(2):
            raw=range(1<<m)
            ledgers=sales(m,s)
            for x,y in product(raw,repeat=2):
                p=x&y
                selected={ledgers[j]for j in range(m)if p>>j&1}
                opened=all(len({w[i]for w in selected})==2 for i in range(m+1))
                yield 0,m,s,x,y,0,p,int(len(selected)==1),int(opened)
def groups():
    for m in range(1,14):
        for s in range(2):
            for a in range(m if m<=9 else 1):
                for p in range(1<<m):
                    if p>>a&1:yield 2,m,s,a,p,0,*details(m,s,a,p)

def threshold():
    for d,top in [(1,9),(2,11),(3,7),(4,5)]:
        for m in range(1,top+1):
            full=(1<<m)-1
            freq=Counter()
            # A repeated photo could be removed without changing the sole
            # ledger, contradicting even the weakest omission requirement.
            for album in combinations(range(1,full+1),d):
                p=full
                for mask in album:p&=mask
                if p.bit_count()!=1:continue
                a=p.bit_length()-1
                missing=[]
                for i in range(d):
                    left=full
                    for j,x in enumerate(album):
                        if i!=j:left&=x
                    missing.append(left)
                b=max(map(int.bit_count,album))
                for s in [0,1]:
                    scores=[details(m,s,a,x)for x in missing]
                    weak=min(t[0]for t in scores)
                    strict=min(t[1]for t in scores)
                    freq[s,b,weak,strict]+=factorial(d)
            for s,h,b in product(range(2),range(1,5),range(m+1)):
                live=all_=0
                for (z,w,x,y),count in freq.items():
                    if z!=s or w>b:continue
                    live+=count*(x>=h)
                    all_+=count*(y>=h)
                yield 1,m,s,d,h,b,live,all_

def tight():
    for h in range(1,7):
        for d in range(1,6//h+1):
            m=2*h*d+1
            full=(1<<m)-1
            sets=[]
            for xs in combinations(range(1,m),2*h):
                chosen=sum(1<<i for i in xs)
                if details(m,0,0,chosen|1)[0]>=h:sets.append(chosen)
            def assign(left,rows):
                if len(rows)==d:
                    assert left==0
                    code=sum(i*7**j for i,mask in enumerate(rows)for j in range(d*h)if mask>>(2*j+1)&1)
                    for i,mask in enumerate(rows):
                        assert details(m,1,0,mask|1)[1]>=h
                        yield 3,m,d,h,code,i,full^mask,mask|1
                    return
                for chosen in sets:
                    if left&chosen==chosen:yield from assign(left^chosen,rows+[chosen])
            yield from assign(full^1,[])

def histories():
    for omit,s,u,v in product(range(3),range(2),range(2),range(2)):
        code=0
        for a,b in product(range(2),repeat=2):
            values=[a,b,(a+b+s)%2]
            del values[omit]
            if values==[u,v]:code+=1<<(2*a+b)
        yield 4,omit,s,u,v,0,code
def build():
    yield from pairs()
    yield from threshold()
    yield from groups()
    yield from tight()
    yield from histories()
def control(rows):
    hist=Counter(row[0]for row in rows)
    data={r[:6]:r[6:] for r in rows}
    assert data[0,5,0,7,25,0]==(1,1,0)
    assert data[1,7,0,3,1,5]==(42,42)
    assert data[1,9,1,2,2,5]==(54,54)
    assert data[2,7,0,0,91,0][:2]==(2,1)
    separated=0
    for kind,m,s,d,h,b,*z in rows:
        if kind==1:
            expected=2*h*d+1<=m and 2*h*(d-1)+1<=b
            assert bool(z[0])==bool(z[1])==expected
            separated+=z[0]!=z[1]
        elif kind==2:assert z[0]>=z[1]
    for h in range(1,7):
        for d in range(1,6//h+1):
            sample=[t for t in rows if t[0]==3 and t[2:4]==(d,h)]
            assert len(sample)==d*factorial(d*h)//factorial(h)**d
    right=data[4,2,0,0,1,0][0]
    wrong=data[4,2,0,1,1,0][0]
    assert right==2 and wrong==8 and right.bit_count()==wrong.bit_count()
    print('PASS cases',sorted(hist.items()),'price cells with different feasible album counts',separated)
    print('PASS the original 42 layouts, 54 at nine signs and h=2, and all ordered minimum layouts at fixed sign zero through 13 signs.')
    print('REJECT the same price means the same protection. Signs 0,1,3,4,6 at fault zero have margins',data[2,7,0,0,91,0])
    print('REJECT replacing the ordered question 01 with 11. One answer in each, masks',right,wrong)

spec=dict(run='One more clue · Room A · #168 and #169',date='28 Dec 2026',
 question='How many signs must each photograph hide if every incomplete album has to survive another clue?',
 scope='Known correction at one wrong sign. The same location and ledger underlie every photo. A hidden sign is possible exactly when it survives all available views.',
 python='Enumerate actual binary lines and the ordered witnesses in the photographs. Restore the permutations of distinct pictures. Generate tight albums from the individual rival sets allowed by the sales.',
 rust='Walk the signed differences. Assign each false location the nonempty set of photos excluding it. Count legal groups, distribute neighboring pairs at the minimum and solve the short coin equations.',
 shared='One fixed repair amount, exact labeled signs and the same public rule for intersecting reports. Both methods count possible locations rather than probabilities. Built in Room A.',
 finding='Two promises about later exclusions have the same sharp price but differ on seven signs. At minimum size the neighboring pairs are forced.',
 breakdown='Paired reports, ordered albums of up to four photographs, anchored and universal witnesses, full minimum layouts at sign zero, and the original wrong-width control.',
 limits='The layout count by factorials is a written corollary checked in a bounded grid. Other public policies or inconsistent reports can change the surviving locations.',
 receipt='python3 -B check.py · results/Comparison.txt · results/rows.txt')
if __name__=='__main__':run(__file__,spec,build,control,6)
