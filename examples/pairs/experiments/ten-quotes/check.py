"""Reviewer A. Enumerate group subsets on the private sheets, then
directly inspect choices of rows on completed quote tables."""
from itertools import combinations,combinations_with_replacement,product
from collections import Counter,defaultdict
from compare import run,stream

def profiles(n,smallest=1):
    if not n:yield ()
    for x in range(smallest,n+1):
        for rest in profiles(n-x,x):yield (x,)+rest

def labels(w):
    code=seen=0
    for x in w:
        seen+=x
        code|=1<<(seen-1)
    return code

def subset(w):
    totals=[0]
    for amount in w:totals.extend([k+amount for k in totals])
    return totals

def orders(n,w):
    cuts=labels(w)
    g=len(w)
    totals=subset(w)
    budget=[0]*(n+1)
    earliest=[g+2]*(n+1)
    earliest[n]=0
    for choice,z in enumerate(totals):
        budget[z]=max(budget[z],choice.bit_count()+1)
        for q in range(1,choice.bit_count()+1):
            k=n-z+q
            earliest[k]=min(earliest[k],q)
    for z,num in enumerate(budget):
        yield 1,n,g,cuts,z,num
    for h in range(g+2):
        menu=sum(1<<k for k,e in enumerate(earliest)if e<=h)
        yield 0,n,g,cuts,h,menu
    if n<=10:
        # All ordered choices of zero, one or two hidden lines.
        one=[min(n,n-z+1)for z in totals]
        two=[0]*(n+1)
        for i,x in enumerate(one):
            for j,y in enumerate(one):
                k=min(x,y,n-totals[i|j]+2)
                two[k]+=1
        for h,s in enumerate(([n],one)):
            cnt=Counter(s)
            yield 2,n,g,cuts,h,*(cnt[k]for k in range(n+1))
        yield 2,n,g,cuts,2,*two

def line_masks(blocks):
    masks=[0]
    for j in range(max(blocks,default=-1)+1):
        block=sum(1<<i for i,v in enumerate(blocks)if v==j)
        masks.extend([z|block for z in masks])
    return masks

def shadows(n,rows):
    masks=[0]
    for row in rows:masks.extend([mask|row for mask in masks])
    return masks

def cover(n,rows):
    full=(1<<n)-1
    return min((i.bit_count() for i,y in enumerate(shadows(n,rows))if y==full),default=-1)

def groupings(n,prefix=()):
    if n==len(prefix):yield prefix;return
    for j in range(max(prefix,default=-1)+2):
        yield from groupings(n,prefix+(j,))

def general(n):
    for blocks in groupings(n):
        groups=sum(x<<(i*2)for i,x in enumerate(blocks))
        masks=line_masks(blocks)
        # Blank lines pad a short selection. Duplicates and permutations
        # cannot change the minimum conflict size.
        options=[list(combinations(masks[1:],h))for h in range(4)]
        for t in range(4 if n<=3 else 3):
            for vis in range(1<<(n*t)):
                rows=[(vis>>(n*i))&((1<<n)-1) for i in range(t)]
                menu=matched=0
                for h,cases in enumerate(options):
                    for hidden in cases:
                        k=cover(n,rows+list(hidden))
                        if k<0:matched=1
                        else:menu|=1<<k
                    yield 3,n,(t<<10)|vis,groups,h,menu,matched

def sheets():
    for side,w in enumerate([(2,2,6),(2,4,4)]):
        groups=[j for j,s in enumerate(w)for _ in range(s)]
        possible=line_masks(groups)
        for h in range(4):
            for flags in range(1<<(3*h)):
                hidden=[possible[(flags>>(3*j))&7]for j in range(h)]
                # Each hidden subview forces its own visible rows.
                costs=[(i.bit_count()+10-z.bit_count(),i,(1023^z))
                       for i,z in enumerate(shadows(10,hidden))]
                k,choice,visible=min(costs)
                yield 4,side,h,flags,0,k,choice,visible,sum(c[0]==k for c in costs)

def build():
    for n in range(1,17):
        for w in profiles(n):yield from orders(n,w)
    for n in range(5):yield from general(n)
    yield from sheets()

def control(rows):
    tally=Counter(x[0]for x in rows)
    print('PASS row counts',sorted(tally.items()))
    vectors=defaultdict(dict)
    zeros=0
    sheet={}
    freq={}
    for kind,n,g,c,h,*v in rows:
        if kind==0:vectors[n,g,c][h]=v[0]
        if kind==2:
            assert sum(v)==1<<(g*h)
            assert sum(1<<k for k,q in enumerate(v) if q)==vectors[n,g,c][h]
            zeros+=sum(v)
            freq[n,g,c,h]=v
        if kind==4:
            sheet[n,g,c]=v
    assert len(vectors)==914 and len(sheet)==1170
    for (n,g,c),r in vectors.items():
        assert r[g]==r[g+1]
        assert all(r[j]&~r[j+1]==0 for j in range(g+1))
    twin=[]
    for key in sorted(vectors):
        n,g,c=key
        if n>10:continue
        for other in sorted(vectors):
            if other[0:2]!=(n,g)or other>=key:continue
            a,b=vectors[key],vectors[other]
            if a[1]==b[1]and a[2]!=b[2]:twin.append((key,other))
    expect={(10,3,labels(w))for w in [(2,2,6),(2,4,4)]}
    assert twin and set(twin[0])==expect
    print('PASS',len(vectors),'integer partitions through 16. Compared',zeros,'ordered assignments through 10.')
    print('PASS first same group count and one-line set, different two-line sets',twin[0])
    for k in sorted(expect):
        print('One-line frequencies',k,freq[(*k,1)])
        for h in range(4):
            which=[i for i in range(11)if vectors[k][h]>>i&1]
            print(k,'hidden',h,'costs',which)
    assert len({tuple(freq[(*k,1)])for k in expect})==2
    assert sheet[0,2,17]==[8,3,1008,1] and sheet[1,2,17]==[6,3,960,1]
    assert not any(v[0]==6 for (side,h,_),v in sheet.items()if side==0 and h==2)
    assert not any(v[0]==8 for (side,h,_),v in sheet.items()if side==1 and h==2)
    print('REJECT transfer of the six and eight prices. Reject equality of one-line frequencies.')
    assert cover(2,[3])==cover(1,[1])==1 and cover(2,[2])<0 and cover(1,[1])==1
    print('REJECT smallest conflict price as a test of every possible subview')

spec=dict(run='Room A · #023 ↔ #200, #201 and #202 · Ten quotes',date='28 Dec 2026',
 question='If every possible shortest explanation has the same length menu with one hidden line, will two hidden lines still agree?',
 scope='Fixed nonempty groups and one binary flag per group per hidden line. Private visible disagreements through 16 quotes, ordered hidden frequencies through 10. Arbitrary visible grids up to four quotes.',
 python='Enumerate actual subsets of groups, inspect all candidate hidden masks for two lines, and compare choices of displayed and withheld rows directly on small general grids.',
 rust='Fill a table of maximum group counts by total. Use unique groups for the two-line frequency calculation, color groups to check every visible residual price, and try full subviews on the two rivals.',
 shared='Same group rules and row costs. Hidden positions are independent across lines and groups. Matching is yes or no. Every quoted price here counts lines of an explanation.',
 finding='Groups 2,2,6 and 2,4,4 agree for one hidden line. With two, only the first allows eight lines as the minimum and only the second allows six. Their one-line frequencies already differ.',
 breakdown='Complete possible price sets, group capacities by total, exact frequency vectors, arbitrary tiny invoices, every completion of both featured sheets through three hidden rows.',
 limits='The first-size search compares positive group sizes with the same number of groups under the private visible rule. A changed permission or a demand for exact matching names is a different question.',
 receipt='python3 -B check.py · results/Comparison.txt · results/rows.txt')
if __name__=='__main__':run(__file__,spec,build,control,5)
