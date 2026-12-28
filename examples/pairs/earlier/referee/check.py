"""Visible boards and labeled blanks first. Search codes by conflicting histories."""
from collections import Counter,defaultdict
from functools import cache
from itertools import product,combinations
from compare import run,stream

@cache
def census(w):
    # R refusal, D honest delay, P/N covered yes/no. Keep the positional multiplicity.
    return Counter(tuple(a.count(x)for x in 'RDPN') for a in product('RDPN',repeat=w))

def outcome(y,n,r,k):
    return int(y+r<=k)+2*int(n+r<=k)

@cache
def actual(y,n,w,k,s,m):
    tags=defaultdict(int)
    one_board=set()
    for r,d,p,j in census(w):
        if r>k or d>s or p+j>m:continue
        seen=r,d,p+j
        mask=outcome(y+p,n+j,r,k)
        tags[seen]|=mask
        if mask==3:one_board.add(seen)
    possible=joint=same=0
    for (r,d,c),label in tags.items():
        # Assigning yes to every hidden ballot selects exactly one full
        # restoration per cause word, so this multiplicity counts tag words.
        many=census(w)[r,d,c,0]
        possible|=label
        joint+=many*(label==3)
        same+=many*((r,d,c)in one_board)
    return possible,joint,same

@cache
def columns(v,w,k,s,m):
    ans={}
    for r,d,p,j in census(w):
        if r>k or d>s or p+j>m:continue
        col=ans.setdefault(r,[0]*(v+1))
        for y in range(v+1):col[y]|=outcome(y+p,v-y+j,r,k)
    return tuple((r,tuple(row))for r,row in sorted(ans.items()))

@cache
def changes(a,b):
    ask=sum(1<<i for i,(x,y)in enumerate(zip(a,b))if x!=y)
    live=sum(1<<i for i,(x,y)in enumerate(zip(a,b))if x*y and x!=y)
    return live,ask
@cache
def minimum(rows,kind):
    if not rows:return 0
    # Restricted-growth words avoid trying the same partition under renamed labels.
    def valid(prefix,budget):
        j=len(prefix)
        if j==len(rows):return True
        for u in range(min(budget,max(prefix,default=-1)+2)):
            if any(u==v and changes(rows[i],rows[j])[kind] for i,v in enumerate(prefix)):continue
            if valid(prefix+(u,),budget):return True
        return False
    return next(a for a in range(1,len(rows)+1)if valid((),a))
def panels():
    for n in range(7):
        for raw in product([0,1,2],repeat=n):
            key=sum(tag*3**j for j,tag in enumerate(raw))
            for k,s,m in product(range(4),range(3),range(3)):
                yield (0,n,key,k,s,m,0,0,*actual(raw.count(2),raw.count(1),raw.count(0),k,s,m))
def codes():
    for n in range(10):
        for w in range(min(7,n)+1):
            d=n-w
            for k in range(n+1):
                for s,m in product(range(w+1),repeat=2):
                    levels=columns(d,w,k,s,m)
                    rows=tuple(a for r,a in levels)
                    values=[set(col)for col in zip(*rows)]
                    see=max((len(mask-{0})for mask in values),default=0)
                    complete=max(map(len,values),default=0)
                    unique=int(all(3 not in mask and not({1,2}<=mask)for mask in values))
                    yield (1,n,w,k,s,m,0,0,len(levels),minimum(rows,0),minimum(rows,1),see,complete,unique)
                    for (r,a),(t,b) in combinations(levels,2):
                        yield (2,n,w,k,s,m,r,t,*changes(a,b))
def build():
    yield from panels()
    yield from codes()

def control(rows):
    hist=Counter(row[0]for row in rows)
    data={row[:8]:row[8:]for row in rows}
    def cost(n,w,k,s,m):return data[1,n,w,k,s,m,0,0]
    assert data[0,4,17,2,0,0,0,0][0]==2 # Y Y N blank
    assert data[0,4,44,2,0,0,0,0][0]==3 # Y Y N N
    assert [cost(5,w,2,min(1,w),0)[-1]for w in range(4)]==[1,0,1,1]
    assert data[0,1,0,0,0,1,0,0]==(3,1,0) # one covered vote
    assert data[0,1,0,0,1,0,0,0]==(3,1,1) # one honest delay
    assert cost(5,2,3,1,1)==(3,3,3,2,2,0)
    assert cost(6,3,3,1,2)==(4,3,4,2,3,0)
    assert cost(8,4,3,1,3)==(4,2,4,2,3,0)
    weaker=empty=delta=0
    for row in rows:
        kind,n,j,k,s,m,t,u,*v=row
        if kind==0:
            assert v[1]>=v[2]
            delta+=v[1]>v[2]
        if kind==1:
            empty+=not v[0]
            weaker+=v[2]>v[1]
            if n<5:assert v[1]<=2
            assert v[3]<=2
    print('PASS counts',sorted(hist.items()),'empty slices',empty,'more labels for contradictions',weaker)
    print('PASS refusal versus vote and one blank at five seats')
    print('REJECT a universal blind bit. Five seats, two blanks, prices',cost(5,2,3,1,1))
    print('REJECT treating infeasibility as free. Eight seats, four blanks, prices',cost(8,4,3,1,3))
    print('REJECT common tags guarantee common actual votes. Different counts on',delta,'named records')

spec=dict(run='The blind referee · Room A · #159, #160 and #161',date='28 Dec 2026',
 question='How many labels let an officer recover the possible truths when only the officer can see the votes?',
 scope='A fixed set of blank seats. Refusals spend faults, honest delays spend time, and covered votes really occurred. The referee knows the blank causes. Neither party sees covered values.',
 python='Enumerate ordered causes and all hidden ballot restorations. Retain the multiplicity of each cause pattern. Compare vote columns and search message assignments by increasing alphabet.',
 rust='Use the budget intervals, count choices of positions by binomial coefficients, and derive costs and disagreements from the two visible-vote thresholds.',
 shared='Fixed stable names and a single binary truth. One-way messages. Same masks, visible board, budgets and meaning of a contradiction. Both programs use exchangeability within identical response types.',
 finding='The informed sender can report one bit on feasible records. A sender blind to votes sometimes needs three labels at five seats and can need arbitrarily many. Covering and delaying are different tests of shared evidence.',
 breakdown='All named boards through six seats on the budget grid. Message prices through nine seats and seven blanks. Every pair of available refusal counts on each slice.',
 limits='The exact price concerns a fixed blank pattern. The referee does not know covered vote values. Prices with a promise of feasibility can be too small to detect a contradiction.',
 receipt='python3 -B check.py · results/Comparison.txt · results/rows.txt')
if __name__=='__main__':run(__file__,spec,build,control,8)
