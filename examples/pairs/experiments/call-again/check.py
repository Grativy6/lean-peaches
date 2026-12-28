"""Two replies on complete binary files. Enumerate request partitions and branch projections."""
from collections import Counter,defaultdict
from itertools import product
from pathlib import Path
from functools import lru_cache
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
from compare import run


def partitions(n):
    # First occurrence of a new request receives the next integer.
    if n==0:
        yield ()
        return
    for p in partitions(n-1):
        for v in range(max(p,default=-1)+2):
            yield p+(v,)


def pack(row):
    return sum(v<<(3*i) for i,v in enumerate(row))


def masks(row):
    return [sum(1<<i for i,w in enumerate(row) if w==v) for v in sorted(set(row))]


def anchors(a,b):
    return sum(1<<k for k in range(len(a)) if
               all(len(set(p[:k]+p[k+1:]))==len(p)-1 for p in (a,b)))


def images(n,keys):
    universe=range(1<<n)
    full=(1<<(1<<n))-1
    feasible={k:set() for k in keys}
    blocks={k:[g for g in masks(k) if g.bit_count()>=2] for k in keys}
    visible=defaultdict(list)
    for g in range(1,1<<n):
        for x in universe:
            if x&g==x:
                visible[g].append(sum(1<<y for y in universe if x==y&g))
    for s in range(full+1):
        allowed={g for g,classes in visible.items() if sum(bool(s&cl) for cl in classes)<=2}
        for p in keys:
            if all(g in allowed for g in blocks[p]):
                feasible[p].add(s)
    return feasible


def inspect(n):
    keys=list(partitions(n))
    full=(1<<(1<<n))-1
    choices=images(n,keys)
    allowed={}
    for a,b in product(keys,repeat=2):
        # S is the set of files that produce first answer 1.
        programs=choices[b] & {full^x for x in choices[a]}
        allowed[a,b]=len(programs)
        skip=anchors(a,b)
        single=int(len(set(a))==n)+2*int(len(set(b))==n)
        assert bool(programs)==bool(skip or single)
        yield (0,n,pack(a),pack(b),0,0,len(programs),single,skip,len(set(a)),len(set(b)),
               len(programs-{0,full}))
        for s in programs:
            # Minimum number of residual states, if the first answer is still visible.
            hi=s.bit_count()
            lo=(1<<n)-hi
            yield (2,n,pack(a),pack(b),s,0,lo,hi,max(lo,hi),
                   int(hi>0)*len(set(b)),int(lo>0)*len(set(a)),int(bool(hi and lo)))
    for s in range(full+1):
        left=[len(set(p)) for p in keys if full^s in choices[p]]
        right=[len(set(p)) for p in keys if s in choices[p]]
        pivot=0
        for j in range(n):
            if all(((s>>x)^(s>>(x^(1<<j))))&1 for x in range(1<<n)):
                pivot|=1<<j
        yield (1,n,s,0,0,0,s.bit_count(),len(left),len(right),min(left),min(right),pivot)
    # This time names are shared across branches. A common renaming
    # preserves who can still have made an observed request.
    def normal(p):
        labels=list(dict.fromkeys(p))
        return tuple(labels.index(v) for v in p)
    for p in partitions(2*n):
        a,b=p[:n],p[n:]
        opt=allowed[normal(a),normal(b)]
        paths=masks(p)
        visible=min(t.bit_count()for t in masks(a)+masks(b))
        together=min(((t&((1<<n)-1))|(t>>n)).bit_count() for t in paths)
        # Only use these as attainable support counts when opt>0.
        yield (3,n,pack(p),0,0,0,opt,len(paths),together,visible,
               int(bool(opt)and together==n),int(bool(opt)and visible==n))


def small(n):
    m=max(n-1,1)
    for x,y,z in product(range(1<<n),repeat=3):
        i=(y&-y).bit_length()-1 if y else 0
        b=x&1
        call=(max(0,i-1)+b)%m
        j=(call-b)%m+1 if n>1 else 0
        reply=x>>j&1
        result=reply if i else b
        assert result==x>>i&1
        yield (4,n,x,y,z,0,i,b,call,reply,result,int(result==z>>i&1))


def dropped():
    # A storage choice is enough precisely on the addresses preserved.
    for domain,kept in product(range(16),repeat=2):
        collisions=0
        for i in range(4):
            if domain>>i&1:
                for x in range(16):
                    if (x>>i&1)!=(x&kept)>>i&1:collisions+=1
        yield (5,domain,kept,0,0,0,domain.bit_count(),kept.bit_count(),
               1<<domain.bit_count(),1<<kept.bit_count(),collisions,int(collisions==0))

# Cross-check the earlier press when every note starts at byte zero.
CUBE=range(256)
FULL=(1<<256)-1
BITS=[sum((x>>i&1)<<x for x in CUBE) for i in range(8)]
PANEL=[0,21,60,86,100,142,146,153,173,183,197,200,240,254]


def catalogue():
    for i,s in enumerate(BITS):
        actions=[0,FULL]+[mask for j,x in enumerate(BITS) if i!=j for mask in (x,FULL^x)]
        for a,b in product(actions,repeat=2):
            yield (a&~s)|(b&s)


names=list(catalogue())
first={}
for i,w in enumerate(names):
    first.setdefault(w,i)


def response(w,tests):
    return sum(((w>>x)&1)<<j for j,x in enumerate(tests))


def pin(w,i,b):
    delta=1<<i
    if b:
        high=w&BITS[i]
        return high|(high>>delta)
    low=w&~BITS[i]
    return low|(low<<delta)



SETTINGS=((171,171,173,173,181,181,213,213),(213,82,84,74,82,42,74,171))
def press():
    groups=defaultdict(list)
    for w,label in first.items():
        b=w&1
        tagged=defaultdict(set)
        for t in range(16):
            i,a=divmod(t,2)
            old=pin(w,i,a)
            if old==w:continue
            y=SETTINGS[b][i]^(255*a)
            second=w>>y&1
            tag=second^(i&1)
            assert tag not in tagged[old]
            tagged[old].add(tag)
            groups[y].append((b,t))
            yield (6,label,first[old],t,0,0,b,y,second,tag,response(w,PANEL),response(old,PANEL))
    for y,entries in groups.items():
        by_branch=[{t for d,t in entries if d==b}for b in (0,1)]
        left,right=by_branch
        yield (7,y,0,0,0,0,len(entries),sum(1<<t for t in left),sum(1<<t for t in right),
               len(left|right),len(left),len(right))


def build():
    for n in range(1,5):
        yield from inspect(n)
        yield from small(n)
    yield from dropped()
    yield from press()

def control(rows):
    assert len(rows)==172341 and all(len(r)==12 for r in rows)
    sectors=[[r for r in rows if r[0]==k]for k in range(8)]
    assert list(map(len,sectors))==[255,65812,87754,4360,4680,256,9216,8]
    keys,bits,assigned,logs,demos,guest,histories,two=sectors
    tables={r[1:4]:r for r in keys}
    count=Counter(r[1:4]for r in assigned)
    assert all(row[6]==count[k]for k,row in tables.items())
    assert all(r[8]>=1<<(r[1]-1)for r in assigned)
    assert all(r[6:8]==(1<<(r[1]-1),)*2 for r in assigned if not tables[r[1:4]][7])
    for n in range(1,5):
        verdicts=[u for u in logs if u[1]==n and u[6]]
        assert max(u[8]for u in verdicts)==[1,2,3,2][n-1]
        assert max(u[9]for u in verdicts)==[1,2,1,1][n-1]
        assert min(max(u[9],u[10])for u in keys if u[1]==n and u[6])==max(1,n-1)
        assert min(u[7]for u in verdicts)==max(1,n-1)
    assert sum(t[1]==4 and t[6]>0 for t in keys)==59
    print('PASS four drawers. 59 workable request shapes among 225. Across one to four drawers, 87754 feasible table and first-answer choices.')
    print('PASS requests alone can always leave all three drawers possible. With the first reply in the log, at most two.')
    assert all(r[10]==r[2]>>r[6]&1 and r[11]==int(r[10]==(r[4]>>r[6]&1))for r in demos)
    assert next(r[11] for r in demos if r[1:5]==(4,13,8,6))==0
    assert next(r[11] for r in demos if r[1:5]==(4,5,8,6))==1
    assert all(r[11]==int((r[1]&r[2])==r[1])for r in guest)
    assert next(r[10]for r in guest if r[1:3]==(15,7))==8
    print('CONTROL keep 0,1,2 on a four-drawer file. Eight file/address errors disappear if both readers deny drawer 3.')
    assert len({(r[1],r[2])for r in histories})==8992
    assert all(r[6]==1152 and r[9:]==(4,2,2) and r[7]&r[8]==0 for r in two)
    bad,good=(next(r for r in histories if r[1:4]==(18,17,t))for t in (0,3))
    assert bad[7]==213 and bad[9]==0 and good[7]==173 and good[9]==1
    assert (names[18]>>42&1)==good[9]
    print('PASS 9216 changed press histories. Each second setting leaves four notes, or two if the first reply is known.')
    print('CONTROL wrong pair map. Reader 18 and notes 0 and 3 would both print 1.')


card=dict(
    run='P11 × #001 × callback · A second call',date='28 Dec 2026',
    question='What can two replies recover about a file, and which target addresses remain possible from a request log?',
    scope='One common first request. All binary files admissible. The next request uses the target and first reply. The file clerk keeps the original. The observer can see the second request alone or the first reply too.',
    python='Group files by their projections on complete blocks. Test the number of possible block values. Enumerate all first-answer functions through four drawers. Apply the independent press example by duplicating the held half of full truth tables.',
    rust='Compute incompatible address pairs on each half and reject a request class containing such a pair. Replay the press by labeled input lookup and an alternate grouping by wire indices.',
    shared='All tapes allowed, first-marker convention, request relabeling, cost model, fixed press device grammar and proposed schedules. The two handoff questions use different admissible inputs.',
    finding='With the first call common, four drawers need three second-request names. Three drawers can all fit each observed request. If the first answer is heard, that ceiling is two. At the press four notes can give one log.',
    breakdown='172341 rows. 255 paired patterns, 65812 first functions, 87754 compatible choices, 4360 shared name patterns, 4680 complete comparisons, 256 domain controls, 9216 repair histories and eight observed groups.',
    limits='Finite counts use one through four drawers. The arbitrary-tape proofs use independent binary files, no dependence on unseen data or time, and a fixed first request. The press control is a separate model.',
    receipt='python3 -B check.py · CARD.md · inputs.json')


if __name__=='__main__':run(__file__,card,build,control,6)
