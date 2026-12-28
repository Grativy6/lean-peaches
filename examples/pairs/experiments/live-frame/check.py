"""A controller that receives one public column per tick.
All coordinates in the printed album are 1-based. Serial actions are
(target frame, named guest, frame retained to the next instant), 0 for none.
"""
from pathlib import Path
from itertools import combinations,product
from functools import lru_cache
from collections import Counter,defaultdict
from hashlib import sha256
import sys
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT.parent))
from compare import run
source=(ROOT/'visits.txt').read_bytes()
assert sha256(source).hexdigest()=='31c6b9c7e8ea0e69f1a32472487b4516baf66880a06a9f5b43bbc19d6ddd44e4'
words=source.decode('ascii').splitlines()
panel=(26,5,304,4,13,16,12)
menu=(71,163,147)
alphabet=(14,15,16)
zero=(0,0,0)
def bit(i,t):return int(words[i-1][t-1])
def packed(q):return sum(1<<(i-1) for i in q)
def screen(t):return sum(bit(g,t)<<j for j,g in enumerate(panel))
screens={i:screen(i) for i in range(1,22)}
absent={i:packed(j for j,w in enumerate(words,1) if w[i-1]=='0')for i in screens}
def loss(s):
    x=(1<<len(words))-1
    for t in s:x&=absent[t]
    return x

def histories():
    for h in range(7):
        for before in combinations(range(1,14),h):
            yield before

def offers(f):
    return [(z,not loss(f+z)) for z in combinations(range(14,22),7-len(f)) if z[0]<=16]

def split(q,key):
    g=defaultdict(list)
    for k in q:g[key(k)].append(k)
    return list(g.values())

def all_public(a):return tuple(screens[j] for j in a)
def constraints(q):
    # For every complete continuation reject precisely the bits that
    # would hide a change of verdict among its legal first dates.
    jobs=defaultdict(dict)
    for seq,w in q:jobs[seq[1:]][seq[0]]=w
    result={}
    for z,d in jobs.items():
        bad=0
        for x,y in combinations(d,2):
            if d[x]!=d[y]:
                bad|=1<<(45-x-y-14)
        result[z]=(packed(t-13 for t in d),packed(t-13 for t in d if d[t]),bad)
    return result

def events(jobs):
    # At and after the next frame, the public columns give all later
    # relevant dates except for the single possible 20/21 tie at the end.
    n=len(next(iter(jobs)))
    conflict=defaultdict(int);printed=defaultdict(int)
    singleton=0
    for z,(_,_,b) in jobs.items():
        if not z or z[0]>16:singleton|=b
        for h in range(n+1):
            printed[all_public(z[:h])]|=b
            conflict[z[:h]]|=b
    for z,(legal,win,bad) in jobs.items():
        d=next(h for h in range(n+1) if conflict[z[:h]]<7)
        pub=next((h for h in range(n+1) if printed[all_public(z[:h])]<7),8)
        # A single worker can choose a bit immediately after today's
        # public column or on the next step after learning today's bit.
        serial=min(pub,d+1)
        yield z,(legal,win,bad,d,serial,pub,conflict[()],singleton)

def exact(q,h,keep=1,lag=4,paths=False,favor=0):
    # Given the known pre-block dates, all remaining words start with a
    # 14/15/16 position. No branch may choose using a later signature.
    n=7-h
    choice={}
    infinity=10**7
    @lru_cache(None)
    def opt(j,ids,stack):
        if all(q[i][1]==q[ids[0]][1] for i in ids):return 0,0,0
        if j>n:return infinity,0,0
        live=[p for p in stack if j-p<=lag]+([j] if j<n else [])
        # Constant answers and the inversion of a tried answer never
        # improve this decision. Testing every guest gives the same cuts.
        acts=[]
        for p in live:
            known=set()
            for g in menu:
                t=tuple(bit(g,q[i][0][p])for i in ids)
                if min(t)==max(t) or t in known:continue
                known.add(t);known.add(tuple(1-y for y in t))
                acts.append((p,g,t))
        if j<n:acts.append((-1,0,(0,)*len(ids)))
        best=infinity
        must=possible=0
        for p,g,t in acts:
            nxt=defaultdict(list)
            for u,i in enumerate(ids):
                sig=screens[q[i][0][j+1]] if j+1<n else 0
                nxt[t[u],sig].append(i)
            # If capacity remains, keeping a free extra position is harmless.
            retain=[a for a in live if p!=a and j-a<lag]
            for save in combinations(retain,min(keep,len(retain))):
                cuts=[opt(j+1,tuple(ls),save)for ls in nxt.values()]
                # Different replies or next signals partition the input.
                price=sum(c for c,a,b in cuts)
                if price>best:continue
                sure=sum(a for c,a,b in cuts)
                possible_here=sum(b for c,a,b in cuts)
                if price<best:
                    best,must,possible=price,sure,possible_here
                    if paths:choice[j,ids,stack]=(p,g,save,nxt)
                else:
                    if paths and favor&possible_here:choice[j,ids,stack]=(p,g,save,nxt)
                    must&=sure
                    possible|=possible_here
            if best==0:break
        if j==n and best==0:
            flags=sum(1<<(packed(q[i][0])>>13) for i in ids)
            return len(ids),flags,flags
        return best,must,possible
    group=tuple(range(len(q)))
    price,forced,possible=opt(0,group,())
    if not paths:return price
    assert price<infinity and keep==1
    plans={}
    def follow(j,ids,stack,route):
        if (j,ids,stack) not in choice:
            assert all(q[i][1]==q[ids[0]][1]for i in ids)
            for i in ids:plans[q[i][0]]=route+(zero,)*(n+1-j)
            return
        p,g,carry,nxt=choice[j,ids,stack]
        a=(h+1+p if g else 0,g,h+carry[0]+1 if carry else 0)
        for ls in nxt.values():follow(j+1,tuple(ls),carry,route+(a,))
    follow(0,group,(),())
    assert len(plans)==len(q) and price==sum(bool(a[-1][1]) for a in plans.values())
    return price,plans,forced,possible
def work(f):
    k=len(f);q=offers(f)
    slots=list(events(constraints(q)))
    amount,paths,forced,possible=exact(q,k,paths=True)
    relaxed=exact(q,k,keep=7,lag=7)
    preview=sum(exact(block,k)for block in split(q,lambda v:all_public(v[0])))
    parts=Counter()
    for day,route in paths.items():
        if route[-1][1]:
            repeat=sum(x<=16 for x in day)
            assert repeat==1 or repeat==2 and k in (4,5)
            parts[0 if repeat==1 else 1 if k==5 else 2]+=1
    return slots,paths,forced,possible,(amount,relaxed,preview,parts[0],parts[1],parts[2])

def tiny(bits,i):
    a=[(bits>>(2*j)&1,bits>>(2*j+1)&1)for j in range(3)if (i>>j)&1]
    # Ask a bit of the row or column first. Retain a branch only if
    # one more question about the OTHER coordinate can always decide.
    def price(row):
        width=len(a) if row else 2
        pool=[(x,y,v)for x,p in enumerate(a)for y,v in enumerate(p)]
        best=99
        for tag in product((0,1),repeat=width):
            groups=split(pool,lambda p:tag[p[0 if row else 1]])
            val=0
            for group in groups:
                if len({p[2]for p in group})<2:continue
                remaining=split(group,lambda p:p[1 if row else 0])
                if any(len({p[2]for p in z})>1 for z in remaining):val=99;break
                val+=len(group)
            best=min(best,val)
        return best
    x,y=price(True),price(False)
    return x,y,min(x,y)

def build():
    for s in combinations(range(1,22),7):
        m=loss(s);mask=(1<<64)-1
        yield (0,packed(s),0,0,0,0,*(m>>(64*j)&mask for j in range(7)),m.bit_count())
    for f in histories():
        recs,_,forced,possible,(a,r,b,x,y,z)=work(f)
        for rest,fields in recs:yield (1,packed(f),packed(rest),0,0,0,*fields)
        yield (4,packed(f),0,0,0,0,*(v>>(64*j)&mask for v in (forced,possible)for j in range(4)))
        yield (2,packed(f),0,0,0,0,max(v[3]for _,v in recs),max(v[4]for _,v in recs),a,r,b,x,y,z)
    for table in range(64):
        prices=[tiny(table,t) for t in range(8)]
        last=min(prices[1][-1]+prices[6][-1],prices[3][-1]+prices[4][-1])
        for t,(r,c,v) in enumerate(prices):
            yield (3,table,t,0,0,0,r,c,v,last,0,0,0,0)
def support(table):
    # The 256 possible suffix masks use four 64-bit words per set.
    d={x[1]:x for x in table if x[0]==2}
    for record in table:
        if record[0]!=4:continue
        head=record[1]
        lo,hi=[sum(w<<(64*i) for i,w in enumerate(record[j:j+4]))for j in (6,10)]
        assert lo&~hi==0
        yield head,d[head][8],lo,hi

def control(table):
    assert len(table)==163744 and all(len(x)==14 for x in table)
    assert Counter(x[0]for x in table)=={0:116280,1:38760,2:4096,3:512,4:4096}
    assert sum(x[0]==0 and x[-1]==0 for x in table)==17213
    assert (ROOT/'roster.js').read_bytes().split(b'`')[1]==source
    assert len(words)==442
    assert all(tuple(bit(g,t) for t in alphabet)==tuple(+(z!=j)for z in range(3))
               for j,g in enumerate(menu))
    assert [v for v in split(range(1,22),lambda t:screens[t])if len(v)>1]==[
        [4,5],[11,12],[14,15,16],[20,21]]
    for g in menu:assert all(bit(g,a)!=bit(g,b)for a,b in [(4,5),(11,12),(20,21)])
    trials=[r for r in table if r[0]==2]
    assert all(r[8]==r[9]==sum(r[11:])and r[8]>=r[10] for r in trials)
    assert [sum(r[j] for r in trials)for j in range(8,14)]==[548,548,330,528,14,6]
    assert Counter((r[6],r[7])for r in trials)=={(0,0):3805,(1,1):229,(1,2):6,(2,2):8,(2,3):27,(3,4):21}
    assert len({r[1] for r in table if r[0]==1 and r[12]==7 and r[13]!=7})==61
    assert len({r[1] for r in table if r[0]==1 and r[11]==8})==54
    assert [int(not loss((1,2,9,t,17,19,g)))for t in alphabet for g in (20,21)]==[1,1,0,1,0,0]
    assert [int(not loss((3,5,7,t,18,19,21)))for t in alphabet]==[0,0,1]
    assert [int(not loss((3,5,7,t,16,18,20)))for t in (14,15)]==[1,0]
    counts=Counter();forced=possible=0
    for head,cost,lo,hi in support(table):
        forced+=lo.bit_count();possible+=hi.bit_count()
        if lo==hi:assert cost==lo.bit_count()
        else:
            assert cost==lo.bit_count()+1
            counts[(hi^lo).bit_count()]+=1
    assert (forced,possible)==(538,561) and counts=={2:7,3:3}

card=dict(
    run='P18 · One question pending',date='28 Dec 2026',
    question='Without a preview of the printed columns, can one reply per step certify every album by the last photo? Who needs a later answer?',
    scope='Seven live positions on the fixed public roster. One local query per position. Serial service can retain one unasked position for up to four steps and use one extra slot. Minimize the number of albums that need the extra slot, counting each once.',
    python='Optimize a decision tree over histories with the same observations. Compare one pending position with unlimited retention and with advance columns. Track the intersection and union of late books over all cheapest strategies.',
    rust='Generate albums from date masks, then construct the three possible refusals with actual guest bits. Decompose the last slot into one or two unresolved positions. Count branches using the row and column price formulas, including tied optima.',
    shared='Printed roster, panel, no answer errors, chronological order, guest menu, legal positions and the promised count of seven. The gate and repeat examples are hand controls. The lead-in dates can be recovered locally before the first ambiguous triple.',
    finding='The first ambiguous choice can require three later columns with immediate answers or four steps on one worker. Serial service reaches a minimum of 548 late albums, falling to 330 with a full sheet preview. Only 538 albums are late in every optimum.',
    breakdown='163744 rows. 116280 complete albums, 38760 continuation groups, 4096 prefixes with cost comparisons, 512 binary verdict tables with subsets, 4096 identity comparisons.',
    limits='The proof pair checks the one-bit condition, refinement, terminal prices and examples. The calendar counts rely on the finite programs and written reduction. One late slot is a model step. There is no hardware measurement or probability model.',
    receipt='python3 -B check.py · python3 -B audit.py · CARD.md · PRICE.md')

if __name__=='__main__':run(__file__,card,build,control,6)
