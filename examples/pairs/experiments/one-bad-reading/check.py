"""Separate possible reports, alarm policies and settings committed before seeing replies."""
from collections import Counter, defaultdict
from itertools import combinations, product
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
from compare import run

A = [0,21,60,86,100,142,146,153,173,183,197,200,240,254,3,42,51,227]
B = A[:14]+[27,79,83,121]
FIVE = [13,81,121,148,223]
SIX = FIVE+[91]
P = [1,7,0,5,3,6,4,2]
U = (1<<256)-1
ALL = range(256)


def move(x):
    return 86 ^ sum(((x>>j)&1)<<i for i,j in enumerate(P))


def rules():
    columns = [sum(((x>>i)&1)<<x for x in ALL) for i in range(8)]
    for i,r in enumerate(columns):
        modes=[0,U]+[y for j,m in enumerate(columns) if j!=i for y in (m,U^m)]
        for f,g in product(modes,repeat=2):
            yield (r & g) | (~r & f)


def take(word,xs):
    return sum((word>>x&1)<<i for i,x in enumerate(xs))


names=list(rules())
multiplicity=Counter(names)
first={}
for i,v in enumerate(names):
    first.setdefault(v,i)


def partitions(group):
    return [sum((names[label]>>x&1)<<j for j,label in enumerate(group)) for x in ALL]


def enough(c,d,n):
    return len({((c>>i)&1,(d>>i)&1) for i in range(n)})==n


def options(group):
    n=len(group)
    m=partitions(group)
    outside=set(m[x] for x in ALL if x not in A)
    raw=sum(1<<v for v in outside)
    polar=len({min(v,((1<<n)-1)^v) for v in outside})
    ready=sum(1<<i for i,(u,v) in enumerate(combinations(SIX,2)) if enough(m[u],m[v],n))
    # A first cut that leaves at most two on each side can be finished
    # independently on each side iff the entire bank separates the group.
    assert len({take(names[l],FIVE) for l in group})==n
    firsts=sum(1<<j for j,x in enumerate(FIVE) if n-2<=m[x].bit_count()<=2)
    return n-1,(n-1).bit_length(),firsts,ready,raw,polar


"""Search the covers three high bytes at a time, meeting all demands for the low pair."""
def covers5(gaps):
    gaps=sorted(gaps,key=lambda d:(d.bit_count(),d))
    all_pairs=(1<<32640)-1
    table=[0]*256
    hit=[]
    for idx,d in enumerate(gaps):
        avoids=0
        block=1<<idx
        for x in range(256):
            if (d>>x)&1:
                table[x]|=block
            else:
                avoids |= (((1<<x)-1) & ~d) << (x*(x-1)//2)
        hit.append(all_pairs ^ avoids)
    low=[(1<<(x*(x-1)//2))-1 for x in range(256)]
    endpoints=[(a,b) for b in range(256) for a in range(b)]
    full=(1<<len(gaps))-1
    for x in range(2,254):
        one=full^table[x]
        for y in range(x+1,255):
            two=one&~table[y]
            for z in range(y+1,256):
                missing=two&~table[z]
                pairs=low[x]
                while pairs and missing:
                    q=missing&-missing
                    pairs&=hit[q.bit_length()-1]
                    missing^=q
                while pairs:
                    bit=pairs&-pairs
                    yield (*endpoints[bit.bit_length()-1],x,y,z)
                    pairs^=bit

def build():
    assert sorted(map(move,A))==sorted(B)
    back=[move(x) for x in ALL]
    assert sorted(back)==list(ALL)
    reverse={y:i for i,y in enumerate(back)}
    inv=[reverse[y] for y in ALL]
    for i,w in enumerate(names):
        target=first[take(w,inv)]
        yield (0,i,i//256,i//16%16,i%16,0,first[w],multiplicity[w],
               take(w,A),take(w,SIX),target,take(names[target],B))
    # Start from legal histories and introduce zero or one transcription error.
    bins=defaultdict(list)
    for w,label in first.items():
        sig=take(w,A)
        bins[sig].append((label,18))
        for j in range(18):
            bins[sig^(1<<j)].append((label,j))
    edges=set()
    four={}
    for t,choices in bins.items():
        labels=[l for l,_ in choices]
        n=len(labels)
        clean=int(choices[0][1]==18)
        assert n<=4 and (n==1 or all(k!=18 for _,k in choices))
        yield (1,t,0,0,0,0,n,clean,*labels,*([2048]*(4-n)))
        if n<2:continue
        positions=sum(1<<k for _,k in choices)
        assert positions.bit_count()==n
        yield (2,t,positions,0,0,0,*options(labels))
        edges.update(combinations(labels,2))
        if n==4:four[t]=partitions(labels)
    demands=set()
    for u,v in sorted(edges):
        gap=names[u]^names[v]
        demands.add(gap)
        sig=take(names[u],A)
        i,j=[k for k,x in enumerate(A) if (gap>>x)&1]
        a,b=sorted((sig^(1<<i),sig^(1<<j)))
        yield (3,u,v,i,j,0,a,b,gap.bit_count(),(gap&-gap).bit_length()-1,take(gap,FIVE),take(gap,SIX))
    for xs in covers5(demands):
        # Complementary assignments give the same split. Four items have
        # exactly three possible balanced splits up to interchanging sides.
        faults=[]
        for t,m in four.items():
            cuts=[min(m[x],15^m[x]) for x in xs]
            size=len(set(cuts)&{3,5,6})
            faults.append((t,size))
            yield (5,t,*xs[:3],256*xs[3]+xs[4],size,*cuts)
        a=[t for t,v in faults if v==0]
        b=[t for t,v in faults if v<2]
        yield (4,*xs,len(a),len(b),min(a,default=262144),min(b,default=262144),
               sum(v for t,v in faults),sum(x in A for x in xs))

def control(rows):
    assert len(rows)==35612 and all(len(r)==12 for r in rows)
    assert Counter(r[0] for r in rows)=={0:2048,1:27802,2:3108,3:1848,4:62,5:744}
    devices,groups,menus,edges,banks,splits=([r for r in rows if r[0]==i] for i in range(6))
    assert all(r[10]==devices[r[10]][6] for r in devices)
    assert len({r[8]for r in devices})==len({r[11]for r in devices})==1642
    hist=Counter(r[6:8] for r in groups)
    assert hist=={(1,1):1642,(1,0):23052,(2,0):2832,(3,0):264,(4,0):12}
    assert sum(r[6] for r in groups)==19*1642
    print('PASS both panels, all 2048 names, 1642 behaviors. Counts by (candidates, clean)',sorted(hist.items()))
    print('PASS incompatible reports',2**18-len(groups),'of',2**18)
    by_report={r[1]:r for r in groups}
    for _,t,pos,_,_,_,retry,new,seq,batch,raw,polar in menus:
        n=by_report[t][6]
        assert pos.bit_count()==n and (retry,new)==(n-1,1 if n==2 else 2)
        assert seq and batch and polar==1<<(n-1)
        if n==4:assert raw==65535
        if t==9660:assert (pos,seq,batch)==(33802,8,8192)
    assert len({names[x[1]]^names[x[2]] for x in edges})==242
    assert all(x[10] for x in edges)
    assert sum(r[6]==0 for r in banks)==22 and min(r[7] for r in banks)==2
    assert all(r[11]==0 for r in banks)
    assert next(r[6:10] for r in banks if list(r[1:6])==FIVE)==(0,4,262144,9660)
    assert len(splits)==len(banks)*12
    print('PASS 1848 distance-two pairs. 62 five-setting banks, 22 work with feedback, none always work with both readings chosen together.')
    assert by_report[9660][8:]==(67,70,1128,1670)
    assert [take(names[i],SIX) for i in by_report[9660][8:]]==[15,61,53,17]
    assert all(take(names[i],A)^9660==1<<j for i,j in [(67,1),(70,10),(1128,3),(1670,15)])
    print('PASS report 001111011010010000. Only 148 splits the four within the five. Add 91 for the simultaneous plan.')
    label=next(r[1] for r in menus if r[10].bit_count()==2)
    print('CONTROL at report',label,'only two literal patterns outside the panel, even though every split up to complement is available.')
    assert take(names[780],A)==(1<<11)|(1<<13)
    assert all(((names[780]>>(x&~8))&1)==0 for x in ALL)
    print('CONTROL 780 under one permanent stuck lead ties constant zero on all 256 settings.')


card=dict(
    run='P11 × #001 × #053 × #150 · Once the alarm rings', date='28 Dec 2026',
    question='If at most one answer is wrong, can two follow-ups always identify the behavior? What if they must be planned together or must repeat old trials?',
    scope='First eighteen trial list. One stable two-read device. One wrong reply across the whole exchange. An invalid initial report spends that budget. Each follow-up is a new measurement.',
    python='Expand the full truth cube, generate reports from each behavior and error position, find pairs via collisions and join triples of high bytes to eligible pairs of lower bytes.',
    rust='Use essential-variable truth tables. Consult the clean lookup on every 18-bit report and its neighbors, try both continuations, compare functions pairwise, and intersect remaining demands after four ordered choices.',
    shared='Device grammar, input order, names, candidate banks, wrong-reply model, label transfer and the fact that a fixed bank must hit every distance-two pair. Both compare behavior, not internal names.',
    finding='At most three retries or two fresh measurements. Five prepared settings suffice with feedback between the two, six with both chosen after the report but before either new answer. A fixed supplement needs five tests.',
    breakdown='35,612 rows. 2,048 names, 27,802 possible reports, 3,108 ambiguous policies, 1,848 hard pairs, 62 five-setting banks and 744 tests on four-way reports.',
    limits='Paired proofs verify coverage on panel A and a hard report. Counts and optimal bank sizes across all choices use two finite programs plus a counting argument. The result keeps the detector. A shared physical fault can defeat repeated measurements.',
    receipt='python3 -B check.py · CARD.md · inputs.json')


if __name__=='__main__':
    run(__file__,card,build,control,6)
