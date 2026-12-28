"""A setting reader, with a separate analytic forecast for the long examples."""
from collections import Counter
from itertools import combinations_with_replacement as multiset
from compare import run,stream

def small(n):
    for bits in range(1<<n):
        def prefix(w,j):return (w&((1<<j)-1)).bit_count()
        lines=[]
        for i in range(n+1):
            for j in range(i,n+1):
                observed=prefix(bits,j)-prefix(bits,i)
                for a in range(observed+1):
                    for c in range(observed,j-i+1):
                        tag=1+512*i+64*j+8*a+c
                        settings=sum(1<<w for w in range(1<<n) if a<=prefix(w,j)-prefix(w,i)<=c)
                        lines.append((tag,settings))
        less,more=[sum(1<<w for w in range(1<<n)if s*(w.bit_count()-bits.bit_count())>0)for s in (-1,1)]
        for count in range(4):
            for sheet in multiset(lines,count):
                kept=[(1<<(1<<n))-1]
                for _,mask in sheet:kept.extend([m&mask for m in kept])
                def bans(rivals):
                    return sum(1<<i for i,m in enumerate(kept)if not rivals&m)
                key=[e for e,_ in sheet]+[0]*(3-count)
                yield (0,n,bits,*key,bans(less),bans(more))

def form(r,exact):
    d=4 if exact else 2
    t=d*(3*r-1)
    lines=[]
    for kind,points in enumerate([[0,*range(d,d*(r+1),d),t],
                                  [0,*range(d*(r+1),d*2*r,d),t],
                                  [t,*range(d*2*r,t,d),0]]):
        for start,end in zip(points,points[1:]):
            if kind and exact:start+=1 if start<t else -1
            x,y=sorted((start,end))
            k=(y+1)//2-(x+1)//2
            lines.append((x,y,0 if kind and start<end and not exact else k,y-x if kind and start>end and not exact else k))
    return t,lines

def honest(n,lines):
    # Each rival contributes the lines it passes. Count settings, not paths.
    spans=[(((1<<(j-i))-1)<<i,a,b)for i,j,a,b in lines]
    failures=[set(),set()]
    for w in range(1<<n):
        if w.bit_count()==n//2:continue
        ok=0
        for i,(s,l,h)in enumerate(spans):
            if l<=(w&s).bit_count()<=h:ok|=1<<i
        failures[int(w.bit_count()>n//2)].add(ok)
    return failures

def family(r,exact):
    n,lines=form(r,exact)
    opponents=honest(n,lines) if n<=20 else None
    a=(1<<(r+1))-1
    b=((1<<r)-1)<<(r+1)
    c=b<<r
    if r<=4:subsets=range(1<<len(lines))
    else:
        # Eight block choices then each omission from one block alone.
        subsets=[0,a,b,c,a|b,a|c,b|c,a|b|c]
        subsets.extend((a if 1<<i<=a else b if 1<<i<=b else c)^(1<<i)for i in range(len(lines)))
    for number,s in enumerate(subsets):
        ends=tuple(int(s&a==a or s&z==z)for z in (c,b))
        if opponents is not None:
            assert ends==tuple(int(not any(w&s==s for w in bucket)) for bucket in opponents)
        yield (1,r,int(exact),number,n,s.bit_count(),*ends)

def build():
    for n in range(5):yield from small(n)
    for r in (2,3,4,5,8,16,32,64,128,256,512):
        for exact in (False,True):yield from family(r,exact)

def control(rows):
    assert all(0<=a<=255 and 0<=b<=255 for *_,a,b in rows)
    print('Full small sheets per n',sorted(Counter(n for t,n,*_ in rows if t==0).items()))
    print('Subsets in both families',sorted(Counter(n for t,n,*_ in rows if t==1).items()))
    for r in (2,3,4):
        for exact in (0,1):
            winners=[[],[],[]]
            for t,k,e,s,n,c,x,y in rows:
                if t!=1 or r!=k or exact!=e:continue
                assert n==(3*r-1)*(4 if e else 2)
                for choice,flag in zip(winners,(x,y,x*y)):
                    if flag:choice.append((c,s))
            best=[]
            for group in winners:
                price=min(group)[0]
                best.append([s for c,s in group if c==price])
            assert best==[[((1<<r)-1)<<(2*r+1)],[((1<<r)-1)<<(r+1)],[(1<<(r+1))-1]]
            print('PASS r',r,'exact',exact,'only cheapest low, high, both',best)
    n,rows=form(3,False)
    assert rows[8]==(12,14,0,1)
    rebel='1111100000001100'
    def fits(r):return all(a<=rebel[i:j].count('1')<=c for i,j,a,c in r)
    assert n==len(rebel) and rebel.count('1')==7 and not fits(rows[7:])
    rows[8]=(12,14,1,2)
    assert fits(rows[7:])
    print('REJECT treating the middle step of a return path as backward. 1111100000001100 has seven swaps.')
    print('Direct settings on both r=2 forms and on the shorter r=3 form. All subsets at r=2,3,4.')
    print('For r>=5 inspect block choices and single omissions only. Last price comparison 1024 versus 513.')

spec=dict(run='Room A · #025 × #198 · Shared lines',date='28 Dec 2026',
 question='Which original reports together force the observed total? Can paying separately for its two bounds waste nearly half the budget?',
 scope='Every reference through four switches and up to three fitting rows with repetition, including empty spans. Two constructed families through selected r=512. All subsets through r=4.',
 python='Intersect literal settings for small sheets. Compare the three-block formula to actual settings through twenty switches, then send the formula alone for larger family members.',
 rust='Keep only inequalities tight on the reference. Search from each end. Check that shifting a closed cut gives a genuine setting for every failed direction.',
 shared='The same interval convention, reference, label order and probe schedule. Reuse a line for both directions. Check one total on a consistent sheet.',
 finding='The seven-line sheets have unique cheapest selections of two, two and three lines. The separate choices are disjoint. For r=512 the two blocks have 1024 lines and the shared block has 513.',
 breakdown='For each small sheet compare two bit tables indexed by every subset. For each family probe compare selected size and both promises.',
 limits='The long Python forecasts use the block argument. Selected probes at larger r do not certify minimality. The hand proof and the two formal examples are separate.',
 receipt='python3 -B check.py · results/Comparison.txt · results/rows.txt')
if __name__=='__main__':run(__file__,spec,build,control,6)
