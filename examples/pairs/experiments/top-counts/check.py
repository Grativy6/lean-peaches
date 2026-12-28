"""Reader A. Combine equal sizes with binomial coefficients. Derive widths
from the actual histogram lists. Compare observed reports after zeroing one slot."""
from itertools import combinations,groupby
from collections import Counter
from math import comb
from compare import run,stream

def profiles(n,start=1):
    if n==0:yield ()
    for j in range(start,n+1):
        for t in profiles(n-j,j):yield (j,)+t
def tag(a):
    total=mask=0
    for x in a:
        total+=x;mask|=1<<(total-1)
    return mask

def report(a):
    counts=[1]
    for x,s in Counter(a).items():
        later=[0]*(len(counts)+s*x)
        for t in range(s+1):
            ways=comb(s,t)
            for i,u in enumerate(counts):later[t*x+i]+=u*ways
        counts=later
    n=sum(a)
    result=[0]*n
    for x,qty in enumerate(counts):
        charge=min(n,1+n-x)
        result[n-charge]+=qty
    assert sum(result)==2**len(a)
    return tuple(result)

def classes(n,rows):
    for gap in range(4):
        ok=[(a,b)for a,b in rows if all(x+gap<=y for x,y in zip(a,a[1:]))]
        yield gap,0,ok
        for g,group in groupby(sorted(ok,key=lambda p:len(p[0])),key=lambda p:len(p[0])):
            yield gap,g,list(group)

def width(rows):
    ordered=sorted(hist for a,hist in rows)
    d=0
    for x,y in zip(ordered,ordered[1:]):
        j=next(i for i,(a,b)in enumerate(zip(x,y),1)if a!=b)
        d=max(d,j)
    before=len({y[:max(d-1,0)]for y in ordered})
    return len(rows),d,before

# Use separate bit fields for prices, then visit actual zeroed reports
# for each reader. The field width is local to a comparison class.
def oracle(rows):
    width=max(max(f).bit_length() for _,f in rows)
    enc=[sum(z<<(j*width)for j,z in enumerate(f))for _,f in rows]
    n=len(rows[0][1])
    cells=[((1<<width)-1)<<(j*width)for j in range(n)]
    def test(bits):
        places=[v for j,v in enumerate(cells)if bits>>j&1]
        take=sum(places)
        clean=set()
        for full in enc:
            x=full&take
            if x in clean:return 0,0
            clean.add(x)
        printed=set()
        for full in enc:
            x=full&take
            if x in printed:return 1,0
            local={x}
            for cell in places:
                y=x&~cell
                if y in printed:return 1,0
                local.add(y)
            printed.update(local)
        return 1,1
    return test

def minimum(n,rows,allowed):
    run=oracle(rows)
    info=[None,None]
    for s in range(len(allowed)+1):
        good=[[],[]]
        for js in combinations(allowed,s):
            bits=sum(1<<j for j in js)
            for i,x in enumerate(run(bits)):
                if x:good[i].append(bits)
        for i in range(2):
            if info[i] is None and good[i]:info[i]=(s,len(good[i]),min(good[i]))
        if all(info):break
    return [v or (-1,0,0)for v in info]

def build():
    for n in range(1,34):
        allrows=[(a,report(a))for a in profiles(n)]
        for a,h in allrows:yield 0,n,len(a),tag(a),0,*h
        for gap,g,s in classes(n,allrows):
            yield 1,n,gap,g,0,*width(s)
            if n<=10 and g==0:
                run=oracle(s)
                for bits in range(1<<n):yield 2,n,gap,bits,0,*run(bits)
            if (n<=10 and g>0)or(n==17 and gap<=1 and g==5):
                for damage,result in enumerate(minimum(n,s,range(n))):
                    yield 3,n,gap,g,damage,*result
    original=[(a,report(a))for a in [(2,3,4,8,16),(1,2,4,9,17),(1,2,4,8,18)]]
    varying=[j for j in range(33)if len({h[j]for a,h in original})>1]
    for damage,result in enumerate(minimum(33,original,varying)):
        yield 4,33,1,5,damage,*result

def control(rows):
    kinds=Counter(r[0]for r in rows)
    assert kinds[0]==53962 and kinds[2]==8184
    print('PASS row types',sorted(kinds.items()))
    labels={r[3]:r[5:]for r in rows if r[:2]==(0,17)}
    a,b=[labels[tag(v)]for v in ((1,1,1,6,8),(1,1,1,7,7))]
    assert a[:5]==b[:5]==(4,3,1,0,0) and (a[5],b[5])==(1,0)
    print('PASS 17 with five groups. First difference at entry six, price 12.')
    for t,n,gap,g,idx,*data in rows:
        if t==1:
            count,d,before=data
            assert (count==1 and d==0 and before==1) or (count>before and d>0)
        if t==1 and (n,gap,g) in [(17,0,5),(17,1,5),(33,0,5),(33,1,5)]:
            print('Prefix',n,'gap',gap,'groups',g,'number, width, distinct one short',data)
        if (t==3 and n==17)or t==4:
            size,total,mask=data
            print('Any positions',('old three'if t==4 else 'all'),n,'gap',gap,'groups',g,'damage',idx,
              'best',size,'tie count',total,'example entries',[i+1 for i in range(n)if mask>>i&1])
    left,right=map(lambda r:list(report(r)),[(10,),(5,5)])
    assert left!=right
    left[4]=right[4]=0
    assert left==right
    print('REJECT reading a lost middle count as a known zero. [10] and [5,5] coincide.')
    assert not any(r[-1] for r in rows if r[:3]==(2,10,0))
    print('PASS no fixed reader rescues the even middle without the group count when repeats are allowed.')

spec=dict(run='Room A · #073 and Ten Quotes · Top counts',date='28 Dec 2026',
 question='How many exact frequencies at the highest prices determine every possible sorted list of group sizes?',
 scope='One independent binary choice per positive group on a private visible sheet. Exact histograms for all 53962 sorted lists with totals 1..33. Separate one-loss tests use a zero in a fixed position.',
 python='Group equal sizes, multiply by the number of labeled choices, sort actual reports to find the last tie, project literal zeroed slips onto each chosen reader.',
 rust='Build counts one weight at a time. Use the general cutoff formula and test prefix classes. Use complementary pairs and a separate comparison of positive disagreements for any-position readers.',
 shared='Same positive integer weights, price order, group spacing rule and loss budget. Positions are known. The outputs are deterministic assignment counts, not statistical samples.',
 finding='For 17 with five groups and repeats allowed, the first six counts suffice and five can fail. With one loss and unknown group count, identical halves can hide the middle at an even total.',
 breakdown='Histograms, exact prefix widths and one-short comparisons, small arbitrary reader masks, finite best readers, and the three old 33-total designs.',
 limits='The sharp clean prefix is different from the cheapest choice of positions. The selected-position search at fixed group count is finite. Recovered sizes do not name the groups or identify individual quotes.',
 receipt='python3 -B check.py · results/Comparison.txt · results/rows.txt')
if __name__=='__main__':run(__file__,spec,build,control,5)
