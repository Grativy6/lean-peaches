"""Search finite decision trees. Every work table carries its own two error balances."""
from collections import Counter,defaultdict
from functools import cache
from itertools import product
from compare import run,stream

def pack(bits,base=2):
    return sum(v*base**i for i,v in enumerate(bits))

def work(n,a,b,yes,no):
    for w in product(range(2),repeat=n):
        r=a-sum(v for v,t in zip(no,w) if t)
        s=b-sum(v for v,t in zip(yes,w) if not t)
        if min(r,s)>=0:yield w,r,s

def tree(n):
    @cache
    def result(family):
        if len({(all(w),e) for w,r,s,e in family})<=1:return 0,0
        best=10**6
        moves=0
        for q in range(n+1):
            if q==n:
                branches=[frozenset(t for t in family if t[3]==e) for e in [0,1]]
            else:
                down=set()
                up=set()
                for w,r,s,e in family:
                    if r>=w[q]:down.add((w,r-w[q],s,e))
                    if s>=1-w[q]:up.add((w,r,s+w[q]-1,e))
                branches=(frozenset(down),frozenset(up))
            # If the opponent can leave exactly this set, the question cannot
            # begin a shortest strategy. Every other child decreases total
            # mass, counting each table once plus its two residual allowances.
            if family in branches:continue
            k=1+max(result(z)[0] for z in branches)
            if k<best:best=k;moves=0
            if k==best:moves|=1<<q
        assert moves
        return best,moves
    return result

def records(n):
    if n==4:
        yield 1,1,(2,2,2,1),(0,0,0,1)
        return
    for a,b in product(range(3 if n<3 else 2),repeat=2):
        for y in product(range(b+2),repeat=n):
            for d in product(range(a+2),repeat=n):
                yield a,b,y,d

def build():
    for n in range(5):
        solve=tree(n)
        for a,b,y,d in records(n):
            key=(n,a,b,pack(y,4),pack(d,4))
            tables=list(work(n,a,b,y,d))
            skills={all(t)for t,r,s in tables}
            for c,p in product(range(3),repeat=2):
                gains={int(u==0 and v==1)for u,v in product(range(2),repeat=2)
                       if c in (2,u)and p in (2,v)}
                yield (0,*key,c+3*p,sum(1<<x for x in skills),sum(1<<e for e in gains),
                       int(len(skills)*len(gains)==1))
            if len(skills)<2:continue
            for g in range(1,16):
                states=frozenset((w,r,s,e)for w,r,s in tables for e in range(2)
                                 if g>>(2*all(w)+e)&1)
                yield (1,*key,g,*solve(states))
            if n>2 and not (n==3 and not any(y+d)):continue
            # Keep every worker, with both effects for the fully able one.
            # Masks over workers are separate from masks over answer pairs.
            rivals=[t for t in tables if not all(t[0])]
            full=next(t for t in tables if all(t[0]))
            for choice in product([1,2,3],repeat=len(rivals)):
                cells=list(zip([*rivals,full],(*choice,3)))
                fam=frozenset((w,r,s,e)for (w,r,s),m in cells for e in range(2) if m>>e&1)
                addr=sum(m<<(2*pack(w))for (w,r,s),m in cells)
                left,right=[solve(frozenset(t for t in fam if t[3]==e))[0]for e in range(2)]
                mask=sum(1<<j for j in {2*all(w)+e for w,r,s,e in fam})
                yield (2,*key,addr,mask,left,right,solve(fam)[0])
        solve.cache_clear()

def control(rows):
    hist=Counter(r[0]for r in rows)
    check=Counter()
    hidden=defaultdict(list)
    unequal=Counter()
    for row in rows:
        tag,n,a,b,y,d,i,*values=row
        if tag==0:
            skills,vote,verdict=values
            if not skills:assert not verdict;check['no fit']+=1
        if tag==1 and i in [6,9,7,11,13,14,15]:
            cost,moves=values
            W=a-sum((d>>2*j)&3 for j in range(n))+sum(max(0,b+1-((y>>2*j)&3)) for j in range(n))
            assert cost==(1 if i in (6,9)else W+1)
            assert moves>>n&1
            if n<4:check['pilot']+=1
            else:check['four']+=1
        if tag==2:
            mask,l,r,joint=values
            assert joint==1+max(l,r)
            key=row[1:6]
            hidden[key].append(joint)
            if mask==15 and not any((a,b,y,d)):
                unequal[n,joint]+=1
    assert check['pilot']==3227 and check['four']==7 and check['no fit']>0
    for (n,a,b,y,d),prices in hidden.items():
        debts=[max(0,b+1-((y>>2*j)&3))for j in range(n)]
        load=min(max(z,sum(debts)-z) for z in
              (sum(v for v,chosen in zip(debts,cut)if chosen)for cut in product(range(2),repeat=n)))
        spare=a-sum((d>>2*j)&3 for j in range(n))
        assert min(prices)==1+spare+load and max(prices)==1+spare+sum(debts)
    # With no errors and two jobs, masks 219 and 255 agree on all answer pairs.
    # In 219 every weak worker has a fault at the job named by the effect.
    proof={r[6]:r[7:]for r in rows if r[:6]==(2,2,0,0,0,0)}
    assert proof[219]==(15,1,1,2) and proof[255]==(15,2,2,3)
    print('PASS rows by type',sorted(hist.items()),'controls',sorted(check.items()))
    print('PASS hidden best and worst over',len(hidden),'records. Empty clean log, full profiles by (jobs,price)',sorted(unequal.items()))
    print('REJECT charging the square by answer pairs alone. Hidden mask 219',proof[219],'free 255',proof[255])

spec=dict(run='Three corners · Room A · #152',date='28 Dec 2026',
 question='What would justify charging a separate question for the effect of a pitch?',
 scope='Stable binary jobs with global error limits and partial votes. For prices, both skill answers fit, the vote after was yes and one matched control reveals its cause in this model.',
 python='Enumerate workers and potential votes. Search binary strategies on sets of workers carrying remaining error balances, allowing a work trial or the control at each turn.',
 rust='Budget which failures can be explained. Use pass deficits for answer-level restrictions. For restrictions on workers, cover every rival with a minimum vector of further passes.',
 shared='The log, two error allowances, exact control and allowed populations. Both readers use the same integer encodings. The programs were written in one room.',
 finding='Dropping a corner keeps the same worst case. Even all four corners together can cost less when the effect points to a particular fault.',
 breakdown='Nine partial vote records per log. All 15 nonempty answer masks on split logs. Extra worker masks keep every worker and allow either effect for a fully able worker.',
 limits='The worker-mask cover argument is on paper with finite checks. The paired adaptive theorem concerns restrictions on answers. A matched control must be justified separately.',
 receipt='python3 -B check.py · results/Comparison.txt · results/rows.txt')
if __name__=='__main__':run(__file__,spec,build,control,7)
