"""Literal records and erasures. No gcd rule or window test in the Python builder."""
from collections import Counter,defaultdict
from itertools import combinations
from functools import cache
from compare import run,stream

def trace(n,ts,i):return tuple((i+t)//n for t in ts)

def bins(n,ts):
    d=defaultdict(list)
    for i in range(n):d[trace(n,ts,i)].append(i)
    return d

def snapshots():
    for n in range(33):
        for g in range(1,33):
            seen=Counter(i//g for i in range(n))
            k=max(seen.values(),default=0)
            yield 0,n,g,0,0,k,max(0,k-1).bit_length()

@cache
def cycle(n,s):
    ticks=[0]
    while (ticks[-1]+s)%n:ticks.append(ticks[-1]+s)
    return tuple(ticks)

@cache
def readings(n,s):
    ts=cycle(n,s)
    groups=bins(n,ts)
    size=max(map(len,groups.values()))
    raw=[None]*n
    first=sum(trace(n,ts,0))
    for seq,floors in groups.items():
        assert len(floors)==size
        scrambled=sum(reversed(seq))
        start=size*(scrambled-first)
        for i in floors:
            assert start+i%size==i
            raw[i]=(len(ts),size,scrambled,first,start)
    return raw

def regular():
    for n in range(1,33):
        for s in range(2*n+1):
            for i,r in enumerate(readings(n,s)):yield (1,n,s,i,0,*r)
    for n in range(1,25):
        for s,u in combinations(range(n+1),2):
            records=[readings(n,r)for r in (s,u)]
            k=max(record[0][1]for record in records)
            bad=0
            for record in records:
                for i,row in enumerate(record):
                    start=row[-1]
                    assert start+(i%k-start)%k==i
                    bad+=int(start+i%k!=i)
            yield 2,n,s,u,0,k,bad

def keep(ts,e):
    # Exactly e omissions suffice. Two words coinciding after fewer erasures
    # can be shortened in the same way until the allowance is spent.
    return combinations(ts,max(len(ts)-e,0))

def schedules():
    for n in range(1,12):
        for mask in range(1<<n):
            ts=[t for t in range(n)if mask>>t&1]
            for e in range(3):
                worst=0
                for xs in keep(ts,e):
                    # Use just the sum. Check it loses no distinction versus the full word.
                    groups=bins(n,xs)
                    assert len({sum(w)for w in groups})==len(groups)
                    for floors in groups.values():
                        assert floors[-1]-floors[0]+1==len(floors)
                        worst=max(worst,len(floors))
                yield 3,n,mask,e,0,worst
    for n in range(1,17):
        for s in range(1,n+1):
            if n%s:continue
            for turns in range(1,4):
                ts=list(range(0,n*turns,s))
                for e in range(3):
                    posted=0
                    secret=defaultdict(set)
                    for xs in keep(ts,e):
                        for word,floors in bins(n,xs).items():
                            posted=max(posted,len(floors))
                            secret[word].update(floors)
                    # Here every surviving group lies inside a contiguous block
                    # of this length. Exhibit a matching label by residue.
                    k=max(map(len,secret.values()))
                    assert all(len({i%k for i in f})==len(f)for f in secret.values())
                    yield 4,n,s,turns,e,posted,k

def smallest(n,conflicts):
    # Try all labelings up to renaming. A new color first appears after its predecessors.
    def grow(v,count,cap):
        if len(v)==n:return True
        return any(grow(v+[x],max(count,x+1),cap)for x in range(min(count+1,cap))
                   if all(j not in conflicts[len(v)]or v[j]!=x for j in range(len(v))))
    return next(k for k in range(1,n+1)if grow([],0,k))

def anonymous():
    for n in range(1,6):
        for mask in range(1,1<<(2*n)):
            ts=[t for t in range(2*n)if mask>>t&1]
            words=defaultdict(set)
            for xs in keep(ts,1):
                for seq,group in bins(n,xs).items():words[seq].update(group)
            conflicts=[set()for _ in range(n)]
            for group in words.values():
                for x in group:conflicts[x].update(group-{x})
            code=sum(1<<(i*n+j)for i,adj in enumerate(conflicts)for j in adj if j<i)
            chrom=smallest(n,conflicts)
            digit=next(k for k in range(1,n+1)if all(len({i%k for i in v})==len(v)for v in words.values()))
            yield 5,n,mask,1,0,code,chrom,digit

def build():
    yield from snapshots()
    yield from regular()
    yield from schedules()
    yield from anonymous()

def control(rows):
    print('Rows per kind',sorted(Counter(r[0]for r in rows).items()))
    assert (0,16,8,0,0,8,3)in rows
    assert (1,16,3,11,0,16,1,26,15,11)in rows
    assert (1,16,4,11,0,4,4,2,0,8)in rows
    assert next(r for r in rows if r[:4]==(2,12,3,4))[5]==4
    assert (4,12,4,2,1,4,8)in rows
    print('PASS #155 three bits. #157 step three recovers floor 11. Step four ties floors 8 through 11.')
    print('PASS posted clock needs 4 labels, hidden clock needs 8 at N=12, two sweeps and stride 4.')
    hidden=defaultdict(set)
    for xs in keep([0,4,8,12,16,20],1):
        for w,f in bins(12,xs).items():hidden[w].update(f)
    assert hidden[0,0,1,1,1]==set(range(8))
    assert [trace(3,[1,5],i)for i in range(3)]==[(0,1),(0,2),(1,2)]
    assert (5,3,34,1,0,200,3,3) in rows
    print('REJECT price from the largest surviving group alone. N=3, ticks 1 and 5 need 3 labels.')
    print('Cases where a fixed residue costs more than unrestricted labels',sum(1 for r in rows if r[0]==5 and r[-1]>r[-2]))
    naive=[r for r in rows if r[0]==2 and r[-1]>0]
    print('REJECT appending the fixed digit directly in',len(naive),'of the two-stride menus.')
    assert (2,12,3,4,0,4,9)in rows
spec=dict(run='Room A · #155, #156 and #157 · Before the lift',date='28 Dec 2026',
 question='Can one passenger label be chosen before the sampling schedule? What if a reading and its timestamp go missing?',
 scope='Aligned snapshots, complete orbits, menus of two strides, arbitrary subsets of the first sweep, repeated divisor-stride sweeps and small two-sweep schedules with an unmarked omission.',
 python='Visit literal floors and ticks. Group matching readings and erasures. Enumerate labelings up to renaming for short ambiguous records.',
 rust='Count cycle phases and block offsets arithmetically. Count gaps after erasures. Compare sorted words by common subsequences and cover floors by independent sets.',
 shared='Same integer meter, starting phase zero, schedule menu and loss model. Both programs use the same numeric row contract and floor numbering. Short hidden records keep multiplicity.',
 finding='On twelve floors with two sweeps at stride four, one missing reading costs four labels if its position is posted and eight otherwise. The two-stride direct-add shortcut fails on 1,504 menus.',
 breakdown='41,155 numeric rows, including 2,600 menus and 1,359 hidden-clock schedules. Each row group has its own key in CARD.md.',
 limits='The checked general loss theorem assumes the surviving ticks are known. The hidden-clock theorem is for one specified schedule. The other hidden-clock computations are finite.',
 receipt='python3 -B check.py · results/Comparison.txt · results/rows.txt')
if __name__=='__main__':run(__file__,spec,build,control,5)
