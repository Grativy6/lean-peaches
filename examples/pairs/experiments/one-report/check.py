"""Python reader. Enumerate whole settings literally and intersect the
set of settings surviving each observation. No distance table is used."""
from functools import cache
from collections import Counter
from itertools import combinations,combinations_with_replacement,product
from compare import run,stream

def tag(i,j,x,y):return 1+512*i+64*j+8*x+y
def mask(s):return sum(1<<x for x in set(s))
def record(n):
    spans=list(combinations(range(n+1),2))
    full=(1<<(1<<n))-1
    at=[[0]+[sum((w>>k)&1 for k in range(i))for i in range(1,n+1)]for w in range(1<<n)]
    choices={}
    for i,j in spans:
        choices[i,j]=[]
        for x,y in combinations_with_replacement(range(j-i+1),2):
            live=sum(1<<s for s,t in enumerate(at) if x<=t[j]-t[i]<=y)
            choices[i,j].append((tag(i,j,x,y),live))
    @cache
    def price(live):
        if live==0:return 0,-1,-1,0,0
        settings=[s for s in range(1<<n)if live>>s&1]
        # The first and last trajectories are extremal at all cuts.
        earliest=max(settings,key=at.__getitem__)
        latest=min(settings,key=at.__getitem__)
        a,b=at[latest],at[earliest]
        for i in range(n+1):
            assert all(a[i]<=at[s][i]<=b[i] for s in settings)
        got=mask(at[s][n]for s in settings)
        for total in range(a[n],b[n]+1):
            h=[min(x,y+total-a[n]) for x,y in zip(b,a)]
            v=sum((h[j+1]-h[j])<<j for j in range(n))
            assert h[0]==0 and h[n]==total and v in settings and at[v]==h
        lo=hi=0
        for z,(i,j) in enumerate(spans):
            counts={at[s][j]-at[s][i]for s in settings}
            x,y=min(counts),max(counts)
            assert len(counts)==y-x+1
            lo+=x<<(3*z)
            hi+=y<<(3*z)
        return got,latest,earliest,lo,hi
    for k in range(4):
        for picked in combinations(spans,k):
            for combo in product(*(choices[x]for x in picked)):
                live=full
                for _,ok in combo:live&=ok
                keys=[v for v,_ in combo]+[0]*(3-k)
                yield 0,n,*keys,*price(live)
    for i,j in spans:
        for (x,a),(y,b)in combinations_with_replacement(choices[i,j],2):
            yield 1,n,x,y,0,*price(a&b)
    for i in range(n+1):
        for k in [0,1]:
            yield 1,n,tag(i,i,k,k),0,0,*price(full if not k else 0)
    price.cache_clear()

def build():
    for n in range(6):yield from record(n)
    for n in range(2,13):
        bits=[[(s>>j)&1 for j in range(n)]for s in range(1<<n)]
        star=[w for w in bits if all(w[0]+v==1 for v in w[1:])]
        hollow=[w for w in bits if sum(w)in (0,n)]
        for kind,worlds in enumerate((star,hollow)):
            yield 2,n,kind,0,0,mask(sum(w)for w in worlds),len(worlds)

def control(rows):
    types=Counter(r[0] for r in rows)
    assert types[0]==252632 and types[2]==22
    counts=Counter()
    for row in rows:
        if row[0]!=0:continue
        bits,late,early=row[5:8]
        counts['empty' if bits==0 else 'mixed' if bits.bit_count()>1 else
               'one setting' if late==early else 'one end only']+=1
    print('PASS row counts',sorted(types.items()))
    print('PASS distinct-section grid',sorted(counts.items()))
    assert counts['empty']==60120 and counts['mixed']==147289
    sample={(r[2],r[3]):r[5:] for r in rows if r[:2]==(0,5)and not r[4]}
    for x,y,want in [(0,0,1),(1,1,6),(3,0,0),(3,3,16)]:
        result=sample[tag(0,3,x,x),tag(1,5,y,y)]
        assert result[0]==want
        print('Five switches',x,y,'support mask and extreme words',*result[:3])
    r=sample[tag(0,3,3,3),tag(1,5,3,3)]
    assert r[1]!=r[2]
    assert (2,4,0,0,0,10,2)in rows and (2,2,1,0,0,5,2)in rows
    print('REJECT two false upgrades. A single end need not identify the switches. Gapped measurements or scattered positions can skip a total.')

spec=dict(run='Room A · #025 × #023 · One report',date='28 Dec 2026',
 question='What does this particular collection of overlapping count ranges force about the route and every switch?',
 scope='One common binary setting. Each section is contiguous and gives every integer between its bounds. All choices of up to three distinct sections through five switches, with separate repeat and boundary checks.',
 python='Filter all actual switch strings by the reports. Compare each attainable section count with the full interval and check every constructed whole total against the surviving settings.',
 rust='Create the two directed bounds per report. Close the signed distances and detect a negative cycle. Extract the sharp endpoints and earliest and latest routes.',
 shared='Same numbered cuts, inclusive bounds, one setting throughout and a crossing as a swap. No error model outside the stated intervals.',
 finding='Counts 3 and 3 force the top track yet allow two settings. Counts 3 and 0 contradict each other. Counts 1 and 1 permit both tracks.',
 breakdown='Whole count masks, extremal settings and bounds for every query section. Repeated spans, empty spans and two separate families that can skip a middle count.',
 limits='A gap inside a reported set or noncontiguous groups can defeat interval filling. A contradiction alone does not identify the faulty report.',
 receipt='python3 -B check.py · results/Comparison.txt · results/rows.txt')
if __name__=='__main__':run(__file__,spec,build,control,5)
