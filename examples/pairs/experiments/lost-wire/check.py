"""Tabulate whole Boolean functions and project them onto the two sides of each lead."""
from collections import Counter,defaultdict
from itertools import product
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
from compare import run

CUBE=range(256)
FULL=(1<<256)-1
BITS=[sum((x>>i&1)<<x for x in CUBE) for i in range(8)]
PANEL=[0,21,60,86,100,142,146,153,173,183,197,200,240,254]
DARK=[0,240,142,109,91,183,197,153,86,234,60]
COPY=[0,240,200,164,90,54,14,254,1,241,205,91]


def catalogue():
    for i,s in enumerate(BITS):
        actions=[0,FULL]+[mask for j,x in enumerate(BITS) if i!=j for mask in (x,FULL^x)]
        for a,b in product(actions,repeat=2):
            yield (a&~s)|(b&s)


names=list(catalogue())
first={}
multiple=Counter(names)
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


def support(w):
    return sum(1<<i for i in range(8) if pin(w,i,0)!=w)


def props(w):
    mask=support(w)
    n=mask.bit_count()
    style=4 if n==2 and w.bit_count()==128 else n
    return mask,style


def plan_input():
    paths=[{},{}]
    for line in Path(__file__).with_name('strategies.txt').read_text().splitlines():
        kind,i,*steps=map(int,line.split())
        assert i==first[names[i]] and names[i] not in paths[kind]
        paths[kind][names[i]]=steps
    assert [len(r) for r in paths]==[129,211]
    return paths


def pack(xs):
    return sum(x<<(8*i) for i,x in enumerate(xs))


def plans(g,kind,active,paths):
    if kind==0:
        return DARK,lambda v:paths[0][v^g]
    if kind==1:
        j=active[0]
        mask=FULL if g&1 else 0
        order=[j]+[h for h in range(8) if j!=h]
        move=[sum(((x>>i)&1)<<h for i,h in enumerate(order)) for x in CUBE]
        fixed=[move[x] for x in COPY]
        return fixed,lambda v:[move[x] for x in paths[1][response(v^mask,move)]]
    if kind==2:
        u,v=active
        free=[h for h in range(8) if h not in active]
        minority=g if g.bit_count()==64 else FULL^g
        z=(minority&-minority).bit_length()-1
        def ask(x,both):
            y=z^(1<<u)
            if both:y^=1<<v
            return y|sum(((x>>i)&1)<<h for i,h in enumerate(free))
        joint=[ask(x,True) for x in (0,21,38,56)]
        branch=[ask(x,False) for x in (0,63)]
        def path(w):
            sig=response(w^g,joint)
            if sig==0:return joint
            return joint+[branch[0 if sig&1 else 1]]
        return joint+branch,path
    return [],lambda w:[]


def check_paths(rows):
    # Same previous answers must always prescribe the same next question
    # (or the same final label). This detects an oracle inside a path table.
    nodes={}
    for v,path in rows:
        assert len(path)==len(set(path)) and all(x in CUBE for x in path)
        state=()
        for x in path:
            assert nodes.setdefault(state,x)==x
            state+=((v>>x)&1,)
        assert nodes.setdefault(state,('end',first[v]))==('end',first[v])


def build():
    profiles={v:props(v) for v in first}
    for i,w in enumerate(names):
        yield (0,i,i//256,i//16%16,i%16,0,first[w],multiple[w],
               response(w,PANEL),w.bit_count(),*profiles[w])
    worlds=defaultdict(lambda:defaultdict(int))
    for v in first:
        for i,b in product(range(8),range(2)):
            g=pin(v,i,b)
            worlds[g][v]|=1<<(2*i+b)
    paths=plan_input()
    for g,group in worlds.items():
        old=first[g]
        mask,kind=profiles[g]
        active=[i for i in range(8) if mask>>i&1]
        fixed,get=plans(g,kind,active,paths)
        test=[(v,get(v)) for v in group]
        check_paths(test)
        assert len({response(v,fixed)for v in group})==len(group)
        tally=Counter(m.bit_count()for v,m in group.items() if v!=g)
        yield (3,old,kind,mask,0,0,len(group),sum(m.bit_count() for m in group.values()),
               group[g].bit_count(),tally[1],tally[2],max(map(int.bit_count,group.values())))
        for v,path in test:
            label=first[v]
            notes=group[v]
            D=v^g
            i0=(D&-D).bit_length()-1 if D else 256
            # Common bit values on all changed settings, vacuous for D empty.
            held0=sum(1<<i for i,m in enumerate(BITS) if D&~m==0)
            held1=sum(1<<i for i,m in enumerate(BITS) if D&m==0)
            derived=sum(((held0>>i&1)|((held1>>i&1)<<1))<<(2*i)
                        for i in range(8) if mask>>i&1==0)
            assert derived==notes
            yield (2,old,label,0,0,0,notes,D.bit_count(),i0,held0,held1,notes.bit_count())
            for i,b in product(range(8),range(2)):
                if notes>>(2*i+b)&1:
                    yield (1,label,i,b,old,0,response(g,PANEL),D.bit_count(),i0,
                           int(v!=g),kind,notes.bit_count())
            yield (4,old,label,kind,len(fixed),len(path),pack(fixed[:6]),pack(fixed[6:]),
                   pack(path[:6]),pack(path[6:]),response(v,fixed),response(v,path))

def control(rows):
    devices,histories,pairs,old,paths=([r for r in rows if r[0]==i] for i in range(5))
    assert all(len(r)==12 for r in rows)
    assert list(map(len,(devices,histories,pairs,old,paths)))==[2048,26272,10634,1642,10634]
    assert len(set(r[8]for r in devices))==1642
    assert Counter((r[2],r[6],r[8],r[9],r[10]) for r in old)=={
        (0,129,16,16,112):2,(1,211,14,210,0):16,(2,25,12,24,0):224,
        (3,1,10,0,0):1344,(4,1,12,0,0):56}
    print('PASS 26,272 histories. In order by visible type, original behaviors',
          '129 constant, 211 literal, 25 corner, 1 three-lead, 1 parity.')
    assert Counter(r[11]for r in pairs)=={1:8768,2:224,10:1344,12:280,14:16,16:2}
    assert all(r[11]==1 or (r[11]==2 and r[7]==64 and devices[r[1]][11]==0)
               for r in pairs if r[1]!=r[2])
    assert sum(r[9]for r in histories)==8768+448
    print('PASS 10634 distinct before/after pairs. 8768 unique, 224 changed two-way, 1642 unchanged.')
    prices={}
    for _,g,v,style,n,d,lo,hi,t,s,word,walk in paths:
        assert response(names[v],[((lo|(hi<<48))>>(8*j))&255 for j in range(n)])==word
        assert response(names[v],[((t|(s<<48))>>(8*j))&255 for j in range(d)])==walk
        prices[style]=max(prices.get(style,(0,0)),(n,d))
    assert prices=={0:(11,9),1:(12,10),2:(6,5),3:(0,0),4:(0,0)}
    print('PASS all 10634 paths. Maxima (fixed, feedback)',sorted(prices.items()))
    print('These are working lists. Check PRICES.md separately for lower bounds.')
    # Local certificates of size two need not share an initial question.
    weak=BITS[2] | (BITS[0]&BITS[1])
    assert weak not in first and pin(weak,0,0)==pin(weak,1,0)==BITS[2]
    print('CONTROL local explanations allow two hidden wires even with a varying old behavior.')


card=dict(
    run='P11 × #001 × #150 · The lost wire',date='28 Dec 2026',
    question='A known repair involved one held input. Without its label, how many devices fit the old readings? Does observing the repaired device identify the fault?',
    scope='Eight independently settable binary leads, one stable two-read behavior, all old replies accurate under one held lead. The repaired instrument is reliable. Distinguish functions and (lead, held value) pairs.',
    python='Tabulate full responses as integers. Duplicate the surviving half for each held value. Recover admissible faults from changed inputs and insensitive leads. Index the decision tree by the actual answer prefix.',
    rust='Normalize essential variables, replay each proposed clamp on fourteen settings, infer the visible reader by lookup, check every input. Compare every pair of restored paths through their first difference.',
    shared='Same name and trial conventions, one-lead physical model, fixed lists and two supplied policy tables. Both test the proposed plans. Neither reader alone establishes their optimality.',
    finding='Changed nonconstant old behavior makes the fault unique. A constant can leave two causes. Seeing a literal before repair leaves 211 possible originals, more than the 129 behind an all-dark view.',
    breakdown='51,230 records. 2,048 descriptions, 26,272 single-lead histories, 10,634 before/after pairs, 1,642 visible groups and 10,634 recovery plans.',
    limits='Paired proofs give the fault criterion, the two-way exception, a failed weakening and the fourteen-input handoff. Historical counts and recovery costs require separate finite arguments. No hardware was measured.',
    receipt='python3 -B check.py · CARD.md · inputs.json · PRICES.md')


if __name__=='__main__':
    run(__file__,card,build,control,6)
