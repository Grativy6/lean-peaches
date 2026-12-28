"""Build actual repaired and held functions, then audit one-bit printing."""
from collections import Counter,defaultdict
from functools import lru_cache
from itertools import combinations,combinations_with_replacement,product
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
from compare import run

OLD=[0,21,60,86,100,142,146,153,173,183,197,200,240,254]
SHARED=[0,255,204,51,240,15]
WIRES=range(8)
ALL=(1<<256)-1
B=[sum(((x>>i)&1)<<x for x in range(256)) for i in WIRES]


def catalogue():
    for i,r in enumerate(B):
        opts=[0,ALL]+[z for j,v in enumerate(B)if i!=j for z in (v,ALL^v)]
        for a,b in product(opts,repeat=2):
            yield (~r&a)|(r&b)


def clamp(f,t):
    i,b=divmod(t,2)
    if b:
        top=f&B[i]
        return top|(top>>(1<<i))
    low=f&~B[i]
    return low|(low<<(1<<i))


def signature(f,trials):
    return sum((f>>x&1)<<j for j,x in enumerate(trials))


def private(t):
    i,b=divmod(t,2)
    return ((1<<(i+1))-1) ^ (255*b)


def paired(t):
    i,b=divmod(t,2)
    return sum((b^(1 if i//2==j//2 else int(i//2>j//2)^(j&1)))<<j for j in WIRES)


def static(t,w):
    z=w^(w>>1)
    index=1 if (z^(z>>2))&1 else 2 if (z^(z>>4))&1 else 0
    return t>>(1+index)&1


def adaptive(f):
    start=f&1
    if f>>255&1==start:
        return 8,[0,255]
    queries=[0,255]
    lo=0
    for k in (4,2,1):
        x=(1<<(lo+k))-1
        queries.append(x)
        if f>>x&1==start:lo+=k
    return lo,queries




def histories():
    labels={}
    for i,f in enumerate(catalogue()):
        labels.setdefault(f,i)
    for f,label in labels.items():
        pools=defaultdict(list)
        w=signature(f,SHARED)
        pivot,steps=adaptive(f)
        for t in range(16):
            g=clamp(f,t)
            if g==f:continue
            x=private(t)
            y=paired(t)
            bits=(f>>x&1,(f>>y&1)^(t>>1&1),static(t,w),
                  t&1 if pivot==8 else int(t//2==pivot))
            pools[g].append((t,bits))
            yield (0,label,labels[g],t,0,0,x,bits[0],y,*bits[1:])
        for g,notes in pools.items():
            if len(notes)==1:continue
            (u,a),(v,b)=notes
            assert all(x!=y for x,y in zip(a,b))
            assert g in (0,ALL)
            yield (1,u,v,g&1,0,0,w,pivot,len(steps),signature(f,steps),
                   sum(x<<j for j,x in enumerate(a)),sum(x<<j for j,x in enumerate(b)))


def fragments():
    # Four two-bit answers proposed as private settings for the four notes
    # on leads 0 and 1. Count only invertible postprocessors here.
    for k in range(256):
        x=[k>>(2*j)&3 for j in range(4)]
        def hit(j,a,b):
            return int(x[j]==(1-a)+2*(1-b))
        outcomes=[(a,b,hit(a,a,b),hit(2+b,a,b)) for a,b in product(range(2),repeat=2)]
        left=sum(c<<(2*a+b) for a,b,c,d in outcomes)
        right=sum(d<<(2*a+b) for a,b,c,d in outcomes)
        valid=sum(1<<z for z in range(16)if all((c^(z>>a&1))!=(d^(z>>(2+b)&1))
                  for a,b,c,d in outcomes))
        off=sum((int(((x[j]>>(j//2))&1)==(j%2)))<<j for j in range(4))
        yield (2,k,0,0,0,0,left,right,valid,off,valid.bit_count(),valid&1)


def graph(cols,m,old=False):
    groups=defaultdict(list)
    full=(1<<m)-1
    for u,v in combinations(range(2*len(cols)),2):
        if u//2==v//2:continue
        a=cols[u//2]^((u&1)*full)
        b=cols[v//2]^((v&1)*full)
        common=a&b
        groups[common if old else min(common,common^full)].append((u,v))
    return groups


def color(edges):
    # A leaf may send either message on an isolated vertex.
    adj=defaultdict(list)
    for u,v in edges:
        adj[u].append(v);adj[v].append(u)
    colors={}
    for u in sorted(adj):
        if u in colors:continue
        colors[u]=0
        todo=[u]
        while todo:
            v=todo.pop()
            for w in adj[v]:
                if w in colors:
                    if colors[w]==colors[v]:return None
                else:
                    colors[w]=1-colors[v]
                    todo.append(w)
    return colors


@lru_cache(None)
def bad(a,b,c,m):
    top=(1<<m)-1
    for bits in range(8):
        x=a^(top*(bits&1))
        y=b^(top*(bits>>1&1))
        z=c^(top*(bits>>2&1))
        if x&y==y&z==z&x:return bits,x&y
    return None


def obstructions():
    for cols in combinations_with_replacement(range(16),5):
        clashes=[]
        for i,j,k in combinations(range(5),3):
            trap=bad(cols[i],cols[j],cols[k],5)
            if trap is not None:clashes.append((i,j,k,*trap))
        assert clashes
        yield (3,*cols,*clashes[0],len(clashes))


def normalized(cols=()):
    if len(cols)>=2:
        groups=graph(cols,6)
        sizes=list(map(len,groups.values()))
        yield (4,len(cols),sum(v<<(5*j) for j,v in enumerate(cols)),0,0,0,
               len(set(cols)),len(groups),sum(color(g) is None for g in groups.values()),
               max(sizes),sum(n*n for n in sizes),sum(v.bit_count() for v in cols))
    if len(cols)<8:
        for v in range(cols[-1] if cols else 0,32):
            if all(bad(a,b,v,6) is None for a,b in combinations(cols,2)):
                yield from normalized(cols+(v,))


def archived():
    cols=[signature(B[i],OLD) for i in WIRES]
    groups=graph(cols,14,True)
    for mask in range(1<<14):
        merged=defaultdict(list)
        for word,edges in groups.items():
            a=word&mask
            merged[min(a,a^mask)].extend(edges)
        missing=[k for k,v in merged.items()if color(v) is None]
        sizes=list(map(len,merged.values()))
        yield (5,mask,0,0,0,0,mask.bit_count(),len(merged),len(missing),
               min(missing,default=16384),max(sizes),int(not missing))


def choices():
    # Each edge has two possible background values. Preserve all 224.
    edges=[]
    cuts=[0]*14
    for u,v in combinations(range(16),2):
        if u//2==v//2:continue
        word=(B[u//2]^(ALL*(u&1)))&(B[v//2]^(ALL*(v&1)))
        for f in (word,word^ALL):
            for j,x in enumerate(OLD):cuts[j]|=((f>>x)&1)<<len(edges)
            edges.append((u,v))

    @lru_cache(None)
    def leaf(active):
        left=active;graph=[]
        while left:
            bit=left&-left
            graph.append(edges[bit.bit_length()-1])
            left^=bit
        return color(graph) is not None

    @lru_cache(None)
    def can(active,budget):
        if leaf(active):return True
        if not budget:return False
        for hit in cuts:
            yes=active&hit
            if yes and yes!=active and can(active^yes,budget-1) and can(yes,budget-1):
                return True
        return False

    for j,cut in enumerate(cuts):
        for b in [0,1]:
            group=cut if b else ((1<<224)-1)^cut
            def seconds(depth):
                return sum(1<<k for k,r in enumerate(cuts)
                           if can(r&group,depth-2) and can(group&~r,depth-2))
            a=seconds(5);d=seconds(6)
            yield (6,j,b,0,0,0,OLD[j],group.bit_count(),a,d,a.bit_count(),d.bit_count())


def ring():
    trials=[0,3,6,12,24,17]
    cols=[signature(B[i],trials)for i in range(5)]
    groups=graph(cols,6)
    for mask in range(1024):
        def visible(e):
            return mask>>e[0]&1 and mask>>e[1]&1
        parts={k:[e for e in group if visible(e)]for k,group in groups.items()}
        sizes=[len(v)for v in parts.values() if v]
        fails=sum(color(v) is None for v in parts.values())
        yield (7,mask,0,0,0,0,mask.bit_count(),sum(sizes),len(sizes),
               len(parts[0]),fails,int(not fails))


def build():
    yield from histories()
    yield from fragments()
    yield from obstructions()
    yield from normalized()
    yield from archived()
    yield from choices()
    yield from ring()

def control(rows):
    assert len(rows)==60666 and all(len(r)==12 for r in rows)
    sections=[[r for r in rows if r[0]==k] for k in range(8)]
    assert list(map(len,sections))==[9216,224,256,15504,18030,16384,28,1024]
    histories,ties,local,triangles,patterns,old,feedback,ring=sections
    assert len({(r[1],r[2])for r in histories})==8992
    assert all(r[10]^r[11]==15 for r in ties)
    assert Counter(r[8]for r in ties)=={2:112,5:112}
    print('PASS all 9216 changed histories. 224 two-note record pairs. Four one-bit encoders separate every tie.')
    assert len({private(t)for t in range(16)})==16
    assert len({paired(t)for t in range(16)})==8
    assert {r[1]for r in local if r[11]}=={57,99}
    assert all((r[9]&3).bit_count()%2==(r[9]>>2).bit_count()%2 for r in local if r[8])
    assert all(r[11]>=1 for r in triangles)
    print('PASS both private choices per wire pair. All 15504 sorted five-trial patterns contain triangle witnesses.')
    counts=Counter((r[1],r[8])for r in patterns)
    assert counts=={(2,0):528,(3,0):3585,(4,0):8055,(5,0):4215,(5,1):72,(6,0):1320,(7,0):240,(8,0):15}
    for row in patterns:
        if row[1]!=8:continue
        cols=[row[2]>>(5*j)&31 for j in range(8)]
        assert list(Counter(cols).values())==[2]*4
        assert sorted(sum((q>>j&1)<<i for i,q in enumerate(cols))for j in range(6))==sorted(SHARED)
    print('PASS 15 normalized eight-column winners, all give the same six sorted settings. 72 triangle-free five-column prefixes still fail.')
    assert all(r[11]==int(r[1]&341!=341) for r in ring)
    print('CONTROL the five-wire ring defeats a common binary rule in exactly 32 of its 1024 note subsets.')
    assert Counter(r[6]for r in old if r[11])=={8:4,9:256,10:492,11:296,12:87,13:14,14:1}
    assert {r[1]for r in old if r[11] and r[6]==8}=={3002,11085,11985,12699}
    assert all(r[8]==0 and r[9]==16383^(1<<r[1]) for r in feedback)
    print('PASS all 16384 saved subsets. Fixed price 8 and guided price 6. Any two different starting settings from the fourteen work for a suitable six-step strategy.')


card=dict(
    run='P11 × #001 × #061 · One bit at the press', date='28 Dec 2026',
    question='How many repaired readings must be available when one bit needs to identify a changed repair note?',
    scope='The sender eventually knows the lead and its held value. The receiver gets two complete fourteen-trial logs plus one bit. A stable two-read rule changed after repair. No request settings, partial replies or timing signals travel.',
    python='Expand full behavior tables. Test note pairs by holding each input, color conflicts by graph traversal, intersect signed columns and split both possible lamp polarities in the saved panel.',
    rust='Identify held devices by trial lookup and verify their full responses. Use parity unions for consistency. Exclude triples by row patterns. Fold opposite backgrounds after the first saved observation.',
    shared='The device grammar, numbering, timing model, old panel, signed input symmetries and proposed encoders. Both use the same corner reduction for the exhaustive layout and archived questions.',
    finding='One private test after the fault is known, two if only the lead was known at request time. Shared tests need five with feedback or six fixed. With the fourteen stored trials only, the prices are six and eight.',
    breakdown='60,666 rows across eight sections. Changed histories, conflicts, private choices, five-trial witnesses, normalized layouts, all subsets, first and second choices and ring controls.',
    limits='The paired laws cover the full shared and private prices and literal-answer orientation. Layout counts, inversion stock and saved-panel minima have separate arguments. Physical privacy of a request is assumed.',
    receipt='python3 -B check.py · CARD.md · inputs.json')


if __name__=='__main__':run(__file__,card,build,control,6)
