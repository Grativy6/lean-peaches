"""Swap the gross values literally, then recompute all stopping scores."""
from collections import Counter
from itertools import accumulate,product
from compare import run,stream

def utility(row,c):
    return list(accumulate((v-c for v in row),initial=0))
def compare(row,c,order):
    before=utility(row,c)
    other=list(row)
    for i in order:other[i-1],other[i]=other[i],other[i-1]
    after=utility(other,c)
    assert sorted(other)==sorted(row)
    assert all(before[t]==after[t] for t in range(len(row)+1)if t not in order)
    return before,after
def winners(scores):
    high=max(scores)
    return sum(1<<i for i,x in enumerate(scores)if x==high)
def point(row,c,i,j,order):
    a,b=compare(row,c,order)
    return winners(a),winners(b),max(a),max(b),a[i]-b[i],b[j]-a[j],max(b)-max(a)
def signature(row,base):return sum(x*base**i for i,x in enumerate(row))

def build():
    for n in range(3,131):
        for variant in (0,1):
            row=[6,3 if variant else 1]+[4]*(n-3)+([1,6]if variant else[6,3])
            cut=n if variant else 1
            a,b=compare(row,4,[cut])
            assert winners(a)==2 and winners(b)==1<<n
            yield 0,n,variant,0,0,cut,a.index(max(a)),b.index(max(b)),max(a),max(b),sum(row)
    for row in product(range(7),repeat=6):
        yield (1,signature(row,7),2,5,0,*point(row,3,2,5,[2,5]))
    for row in product(range(9),repeat=3):
        for i,j in ((1,2),(2,1)):
            for reverse in (0,1):
                steps=[j,i]if reverse else [i,j]
                yield (2,signature(row,9),i,j,reverse,*point(row,4,i,j,steps))
    for d,h in product(range(2,41),repeat=2):
        x,z=d//2,h//2
        r,s=d-x,h-z
        c=max(r,s)
        standard=None
        for w in range(1-x,z):
            chosen=r-z+w
            tail=list(range(1-c,c))
            tail.remove(chosen)
            row=[c+v for v in [1,x,-r,chosen,-s,z]+tail]
            a,b=compare(row,c,[2,5])
            assert min(row)>=0
            changes=[y-x for x,y in zip(a,b)]
            stock=(sorted(row),changes)
            if standard is None:standard=stock
            assert standard==stock
            assert winners(a)==1<<2 and winners(b)==1<<5
            assert max(b)-max(a)==w
            assert (a[2]-b[2],b[5]-a[5])==(d,h)
            label=a[5]+h-a[2]+x-1
            assert 0<=label<x+z-1 and label+1-x==w
            yield 3,d,h,w,0,c,len(row),sum(row),a[2],b[5],label,x+z-1
    for d,h in product(range(1,25),repeat=2):
        c=d+h
        for w in range(-d,h+1):
            if not -d<2*w<h:continue
            row=[c+d+w,c+w-h,c+w]
            a,b=compare(row,c,[2,1])
            assert min(row)>=0 and winners(a)==2 and winners(b)==4
            assert (a[1]-b[1],b[2]-a[2],max(b)-max(a))==(d,h,w)
            yield 4,d,h,w,0,c,sum(row),a[1],b[2]

def control(rows):
    print('Rows per kind',sorted(Counter(r[0]for r in rows).items()))
    disjoint=Counter();touch=Counter();exceed=Counter()
    for kind,code,i,j,reverse,*values in rows:
        if kind not in (1,2):continue
        old,new,A,B,d,h,w=values
        if old!=1<<i or new!=1<<j:continue
        if kind==1:
            assert d>=2 and h>=2 and -(d//2)<w<h//2
            disjoint[w]+=1
        else:
            assert reverse==1 and -d<2*w<h
            touch[w]+=1
            if d>=2 and h>=2 and not -(d//2)<w<h//2:exceed[w]+=1
    assert sum(disjoint.values())==828
    print('Strict 2 to 5 changes',sorted(disjoint.items()))
    print('Overlapping strict moves',sum(touch.values()),'outside the separated rule with drop and rise at least two',sum(exceed.values()))
    assert exceed[-1] and exceed[1]
    assert [r[3]for r in rows if r[:3]==(3,4,4)]==[-1,0,1]
    assert [r[3]for r in rows if r[:3]==(3,3,3)]==[0]
    assert [r[3]for r in rows if r[:3]==(4,3,3)]==[-1,0,1]
    print('PASS all three outcomes share one stock and score changes at d=h=4.')
    print('REJECT using separated bounds on overlapping edits at d=h=3.')
    a,b=compare([6,1,7],4,[1])
    assert winners(a)==10 and winners(b)==8 and max(a)==max(b)
    print('REJECT strict loss from a chosen stop when a tie was present.')

spec=dict(run='Room A · #153 × #155 · The same changes',date='28 Dec 2026',
 question='If we know every change in the stopping scores, do we know whether the reader gained?',
 scope='Integer values, fixed positive cost and the option to stop at zero. Six-reply and three-reply grids retain ties. Separate and overlapping constructions are counted independently.',
 python='Swap the actual gross reply values. Rebuild each prefix, keep every winner, compare the whole stock and all changes across each constructed family.',
 rust='Reflect the current stopping score in its two neighbors, in edit order. For the longer families predict the requested statistics from the bounds.',
 shared='Same integer model, index ordering, stops, test domains and row layout. The constructive predictions use the mathematical argument. Programs were written in one room.',
 finding='The same exact changes at every stop can hide loss, equality or gain. At odd changes an overlapping pair can exceed the separate-swap range.',
 breakdown='One swap, all six-reply rows at cost 3, both orders on short overlapping pairs and constructive witnesses for every integer in the stated finite ranges.',
 limits='The paired interval is a statement of attainable values across records. A particular inventory can narrow it. A tie between stops changes the hypotheses.',
 receipt='python3 -B check.py · results/Comparison.txt · results/rows.txt')
if __name__=='__main__':run(__file__,spec,build,control,5)
