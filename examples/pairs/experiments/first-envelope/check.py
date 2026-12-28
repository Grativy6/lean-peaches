"""Forward occupied slices and interval search. For arbitrary openers,
select distinguishing addresses by dynamic programming on two parallel paths."""
from collections import Counter,defaultdict
from functools import cache
from itertools import combinations
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from compare import run

def truth(i,b):
    a=(1,16,32)[i]
    r=[x for x in range(66) if x not in (a,65-a)]
    return set(r[:b]+r[b+17:])

RACK=(1,32,33,64,18,20,22,24,26,28,30,35,37,39,41,43,45,47)
WORLD=[(i,b,truth(i,b))for i in range(3)for b in range(48)]
JOBS=[w for w in range(67)if w not in (16,49)]
def branch(s):return 2*int(16 in s)+int(49 in s)

def address(k):return 34+k if k%2 else 16+k

SLOTS=RACK+(23,42)
PANELS=[(1,0),(2,24),(2,41),(2,39),(3,22),(3,23),(3,24),(3,41),(3,42),(3,43),(4,24),(4,41)]
def first(r,q):
    if r==1:return RACK
    return (39,26)if q==39 else (q,)
def schedule(case,s,w):
    r,q=PANELS[case]
    backward=q>=41
    def rev(x):return 65-x if backward else x
    q=rev(q)
    opening=first(r,q)
    batches=[]
    def ask(js):
        js=tuple(js)
        p=tuple((rev(j),int((rev(j)in s)^(rev(j)==w)))for j in js)
        assert p and not any(a==b for t in batches for a,_ in t for b,_ in p)
        batches.append(p)
        return dict(zip(js,(v for _,v in p)))
    data=ask(opening)
    a,b=rev(16)in s,rev(49)in s
    if not(a or b):return 1,batches
    if not(a and b):
        def side(x):return 65-x if a else x
        if r>1:data.update(ask(map(side,[33,64,18,32,1] if r==2 else [33,64,18])))
        u,v,c=[data[side(x)]for x in [33,64,18]]
        if u!=v:return 2*v,batches
        t=side(32 if c else 1)
        if r>=3:data.update(ask([t]))
        return 2*int(data[t]!=c),batches
    if r==1:
        if data[1]==data[64]:return 2*data[1],batches
        return 2*(sum(data[address(j)]^(j%2) for j in range(1,15))%2),batches
    if q==39:
        if data[39] and data[26]:return 2*ask([1])[1],batches
        l=0 if data[39] else 10 if data[26] else 5
        h=l+4
        steps=[1]
    else:
        l,h=(((8,14)if data[q] else (0,7)) if q==24 else
             ((6,14)if data[q] else (0,5 if q==22 else 7)))
        steps={2:[1],3:[3,1],4:[4,2,1]}[r]
    for j,d in enumerate(steps):
        if l==h:break
        ticks=list(range(l+d,h+1,d))
        data=ask(([]if j else [1,64])+[address(k) for k in ticks])
        if j==0 and data[1]==data[64]:return 2*data[1],batches
        for t in ticks:
            if not (data[address(t)]^(t%2)):break
            l=t
        h=min(h,l+d-1)
    assert l==h
    return 2*(l%2),batches

def plans():
    for case,(r,q)in enumerate(PANELS):
        request={}
        for i,b,s in WORLD:
            for w in JOBS:
                out,packets=schedule(case,s,w)
                assert out==i and len(packets)<=r
                step=reply=0
                for j,packet in enumerate(packets):
                    key=(branch(s)if j else 4,step,reply)
                    qs=tuple(x for x,v in packet)
                    assert request.setdefault(key,qs)==qs
                    for x,v in packet:
                        k=SLOTS.index(x)
                        step+=(j+1)*5**k
                        reply+=v<<k
                yield (0,case,i,b,w,0,branch(s),out,len(packets),sum(map(len,packets)),step,reply)
ENDS={1,64}
VERTICES=[*range(17,32),*range(34,49)]
EDGES=[(x,x+1)for x in [*range(17,31),*range(34,48)]]+[(x,x+18)for x in range(17,31)]
@cache
def cover(edges):
    # Keep only the best placement for each choice in the last column.
    dp={0:(0,0)}
    for x in range(15):
        l,r=17+x,34+x
        new={}
        for b in range(4):
            valid=[]
            for a,(c,m)in dp.items():
                if (l-1,l)in edges and not((a|b)&1):continue
                if (r-1,r)in edges and not((a|b)&2):continue
                if (l-1,r)in edges and not(a&1 or b&2):continue
                valid.append((c+b.bit_count(),m|((b%2)<<x)|((b//2)<<(15+x))))
            if valid:new[b]=min(valid)
        dp=new
    return min(dp.values())
def census():
    for n in range(3):
        for q in combinations(JOBS[:-1],n):
            x,y=(*q,*([66]*(2-n)))
            inner=[j for j in q if j not in ENDS]
            sets=defaultdict(lambda:[[],[]])
            for i,b,s in WORLD:
                if branch(s)!=3:continue
                code=sum(int(j in s)<<k for k,j in enumerate(inner))
                sets[code][i//2].append(s)
            top=0
            for response in range(1<<len(inner)):
                a,c=sets[response]
                diffs={frozenset((s^t)-ENDS) for s in a for t in c}
                edges=frozenset(tuple(sorted(e))for e in diffs if len(e)==2)
                edge_mask=sum(1<<EDGES.index(e)for e in edges)
                k,panel=cover(edges)
                used={j for i,j in enumerate(VERTICES) if (panel>>i)&1}
                assert len(used)==k and used.isdisjoint(q)
                assert all(any(u in e and v in e for u,v in edges) and used&e for e in diffs)
                assert bool(k)==bool(a and c)
                assert all(used&set(e)for e in edges)
                yield 1,n,x,y,response,0,len(a),len(c),edge_mask,len(edges),k,panel
                top=max(k,top)
            e=len(set(q)&ENDS)
            price=n+2-e+top
            assert 2-e+top>=5
            yield 2,n,x,y,0,0,e,top,price,price-n,int(price==8),int(price==10)
def build():
    yield from plans()
    yield from census()

def control(rows):
    assert Counter(x[0]for x in rows)=={0:112320,1:7940,2:2081}
    print('PASS 112320 transcripts, 7940 reply classes and 2081 first lists.')
    trials=[x for x in rows if x[0]==0]
    graphs=[x for x in rows if x[0]==1]
    totals=[x for x in rows if x[0]==2]
    for case,(r,q)in enumerate(PANELS):
        section=trials[case*9360:(case+1)*9360]
        assert len(section)==9360 and all(x[1]==case and x[2]==x[7]and x[8]<=r for x in section)
        high=max(x[9]for x in section)
        assert high==[18,10,10,8,7,7,7,7,7,7,6,6][case]
        used={j for x in section for j in range(20)if x[10]//(5**j)%5}
        assert len(used)>=18
        print('PASS mode',case,'trips',r,'first',first(r,q),'worst',high,'pool',len(used))
    assert len(set(x[8]for x in graphs))==475
    print('PASS 475 distinct residual graphs including empty. Cover and matching sizes agree.')
    assert [x[2:4]for x in totals if x[8]==8]==[(26,39)]
    assert [x[2]for x in totals if x[1]==1 and x[8]==10]==[24,41]
    for j in range(3):print('Total for',j,'opening questions',sorted(Counter(x[8]for x in totals if x[1]==j).items()))
    costs={x[2:4]:x[8]for x in totals}
    assert all(costs[q]==10 for q in [(26,38),(25,38),(25,39)])
    for j,k in costs:
        if k!=66:assert costs[j,k]==costs[65-k,65-j]
    print('CONTROL 26 and 38 cost ten. The same first fifteen cuts alone did not distinguish 38 from 39.')
    assert all((38 in s)==(39 in s)for i,b,s in WORLD if b in range(16,31)and i==2*(b%2))
    assert (38 in truth(2,20))!=(39 in truth(2,20))
    print('CONTROL C20 distinguishes 38 from 39. On the two protected yes branch, two more yes replies at 39 and 26 force the fault into the opener.')
    assert all(not {26,39}<=s for _,_,s in WORLD if branch(s)==3)
    assert any(x[1]==3 and x[6]==3 and x[9]==3 for x in trials)
    # Hold the request and outcomes fixed while violating the one-fault premise.
    s=truth(0,22)
    assert schedule(3,s^{1,64},66)[0]==2
    print('CONTROL A22 with both ends wrong looks like C. Two simultaneous inversions are outside the guarantee.')
card=dict(run='Gen 1 #064 · The first envelope',date='28 Dec 2026',
 question='What must we send before the two protected answers arrive? Can the first pair be replaced?',
 scope='One permanent wrong ordinary address. Two protected replies at 16 and 49 arrive with the first batch. Identify only the letter. A first trip with zero ordinary questions counts.',
 python='Remove the occupied slice, execute interval strategies and group honest interior readings. Cover every two-place conflict by dynamic programming across adjacent columns.',
 rust='Calculate occupied ranks, derive the possible breakpoints, find disjoint rival edges by matching, then force a minimum cover by excluding large addresses in slot order.',
 shared='Cut geometry, truthful pair, permanent fault, requested letter, named strategies and address numbering. The price argument uses a separate correspondence between a conflict edge and two actual histories.',
 finding='Two rounds and two ordinary questions up front need eight overall, uniquely 26 and 39 first. Either 24 or 41 alone reaches ten. In three rounds six different single openers reach seven.',
 breakdown='112,320 trial histories across twelve modes. 7,940 possible and empty reply classes. 2,081 empty, one-address and two-address openings.',
 limits='The proof pair covers the budget formula and optimal first choices at the stated caps. The complete price census uses two finite programs and a graph argument. Two bad addresses are outside the rule.',
 receipt='python3 -B check.py · inputs.json · CARD.md')
if __name__=='__main__':run(__file__,card,build,control,6)
