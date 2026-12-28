"""Build the exact table by literal binary words. The two transforms
propagate minimum costs up to supersets and disjoint families down to subsets."""
from itertools import combinations,product
from collections import Counter
from compare import run,stream

def line(i,j,w):
    k=(w&((1<<j)-(1<<i))).bit_count()
    return i,j,k,k

def catalogue(kind,n,w):
    rows=[]
    groups=[]
    for i,j in combinations(range(n+1),2):
        r=line(i,j,w)
        choices=[r]
        if kind==1 and 0<r[2]<j-i:choices.extend([(i,j,r[2],j-i),(i,j,0,r[2])])
        groups.append([0]+[1<<(len(rows)+x)for x in range(len(choices))])
        rows.extend(choices)
    masks=range(1<<len(rows)) if kind==0 else (sum(c) for c in product(*groups[::-1]))
    return rows,masks

def raw(n,w,rows):
    count=len(rows)
    allmask=(1<<count)-1
    full=(1<<(1<<n))-1
    less=sum(1<<a for a in range(1<<n) if a.bit_count()<w.bit_count())
    more=sum(1<<a for a in range(1<<n) if a.bit_count()>w.bit_count())
    failures=[0]*(1<<n)
    passing=[full]
    for index,(i,j,l,u)in enumerate(rows):
        span=(1<<j)-(1<<i)
        ok=0
        for x in range(1<<n):
            if l<=(span&x).bit_count()<=u:ok|=1<<x
            else:failures[x]|=1<<index
        prior=passing.copy()
        passing.extend(s&ok for s in prior)
    assert not failures[w]
    prices=[[15 if live&wrong else s.bit_count() for s,live in enumerate(passing)]
            for wrong in (less,more,less|more)]
    # Remove only supersets. Disjointness survives replacing a set by a subset.
    # On a feasible restriction every rejection is nonempty.
    rejects={failures[x]for x in range(1<<n)if x.bit_count()!=w.bit_count()}
    minimal=[v for v in sorted(rejects) if not any(u!=v and u&v==u for u in rejects)]
    value=[0]*(allmask+1)
    def grow(start,spent,banned,k):
        index=allmask^banned
        if value[index]<k:value[index]=k
        for j in range(start,len(minimal)):
            edge=minimal[j]
            grow(j+1,spent|edge,banned|(spent&edge),k+1)
    grow(0,0,0,0)
    for i in range(count):
        bit=1<<i
        for left in range(0,allmask+1,bit*2):
            for a in range(left,left+bit):
                b=a+bit
                for p in prices:
                    if p[a]<p[b]:p[b]=p[a]
                if value[b]>value[a]:value[a]=value[b]
    return *prices,value

def chunk(kind,n,w,rows,masks):
    low,high,both,disjoint=raw(n,w,rows)
    block=[]
    for trial,s in enumerate(masks):
        l,h,z=low[s],high[s],both[s]
        d=disjoint[s] if z!=15 else 15
        assert (z==15)==(15 in (l,h))
        if z!=15:assert max(l,h)<=d<=z<=l+h<=2*d
        block.append(l+16*h+256*z+4096*d)
        if len(block)==8:
            yield (kind,n,w,trial-7,8,sum(x<<(16*k)for k,x in enumerate(block)))
            block=[]
    if block:yield (kind,n,w,trial+1-len(block),len(block),sum(x<<(16*k)for k,x in enumerate(block)))

def named():
    # In this part and in the editor use the displayed order.
    yield 2,'101',[(0,2,1,1),(1,3,1,1),(0,3,2,3),(1,2,0,0)]
    yield 3,'0110',[(0,1,0,0),(0,3,2,2),(1,3,2,2),(2,4,1,1)]
    yield 4,'101010',[(0,1,1,1),(1,4,1,1),(0,4,2,2),(2,3,1,1),(3,6,1,1),(2,6,2,2)]

def build():
    for kind,max_n in [(0,5),(1,3)]:
        for n in range(1,max_n+1):
            for w in range(1<<n):yield from chunk(kind,n,w,*catalogue(kind,n,w))
    for kind,word,rows in named():
        yield from chunk(kind,len(word),int(word[::-1],2),rows,range(1<<len(rows)))

def control(rows):
    allcases=Counter()
    feasible=Counter()
    extreme=Counter()
    gap=Counter()
    for kind,n,w,first,length,number in rows:
        key=kind,n
        assert 0<number<(1<<(16*length))
        for j in range(length):
            a=(number>>(16*j))&65535
            l,h,z,d=a%16,(a>>4)%16,(a>>8)%16,a>>12
            allcases[key]+=1
            if z==15:continue
            feasible[key]+=1
            if z>d:gap[key]+=1
            if z==2*d:extreme[key]+=1
            if (kind,first+j) in {(2,15),(3,15),(4,63)}:
                assert (l,h,z,d)=={2:(1,1,2,1),3:(1,2,3,2),4:(2,2,4,2)}[kind]
                print('PASS named full sheet',kind,'low high both disjoint',l,h,z,d)
    for k in sorted(allcases):
        print('kind and n',k,'tested',allcases[k],'joint attainable',feasible[k],'gap',gap[k],'ratio two',extreme[k])
    assert all(allcases[0,n]==2**(n+n*(n+1)//2) and not extreme[0,n] for n in range(1,6))
    assert extreme[1,3] and not extreme[1,2] and not extreme[1,1]
    print('PASS',sum(allcases.values()),'logical cases. Each block stores up to eight separate answers.')
    print('REJECT price always matches disjoint rivals. Exact six-switch example costs four against two.')

spec=dict(run='Room A · #025 × #198 · Overlapping objections',date='28 Dec 2026',
 question='Does the largest disjoint collection of wrong settings give the true minimum price of a proof?',
 scope='All exact sheets on one to five switches, one report per nonempty interval at most. Canonical one-sided options through three switches. All subsets of three named examples.',
 python='Enumerate actual words. Mark which lines each wrong word fails. Propagate minimum prices toward larger sheets, and maximum disjoint families toward smaller sheets.',
 rust='Split cuts into two sides closed under free tight arrows. Cover the outgoing reports recursively and maximize disjoint boundaries by including or skipping each one. Also compare the two one-direction prices with their packings.',
 shared='Same reference bits, cost by line, interval conventions, list of named examples and packing of integer results. Both remove redundant supersets of failure sets.',
 finding='One direction has equal prices. Requiring an exact total costs at most twice the disjoint bound. Six switches reach twice the bound even with exact readings. The exact grid through five never does.',
 breakdown='1,067,832 indexed cases in 133,482 blocks, up to eight cases each. Four fields per case, with 15 for an impossible promise. Distinct grids can revisit a sheet.',
 limits='Finite census for the smallest exact switch count. The paired theorem supplies the universal price comparison, independently of the grid. No assumption about cheapest contradictory sheets.',
 receipt='python3 -B check.py · results/Comparison.txt · results/rows.txt')
if __name__=='__main__':run(__file__,spec,build,control,4)
