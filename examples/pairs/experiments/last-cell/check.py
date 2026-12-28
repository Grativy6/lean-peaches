"""Search for the shortest evidence by direct truth columns and minimal hitting sets."""
from pathlib import Path
from itertools import product,combinations_with_replacement
from functools import cache
from collections import Counter
import json
from compare import run,sha,stream

ROOT=Path(__file__).resolve().parent
CODE=18**4
ALL=(1<<48)-1
MOVES=tuple(product(range(3),combinations_with_replacement(range(3),2)))
SHEETS=((3,7,9,10,22,23,27,35,42,43),(3,8,9,10,22,23,30,35,42,43))

def check_origin():
    for k,h in json.loads((ROOT/'origin/pins.json').read_bytes())['inside'].items():
        assert sha((ROOT/k).read_bytes())==h,k

def execute(program):
    # Four inputs at once. A column runs from its least significant bit (00) to 11.
    state=[12,10,0]
    taps=0
    for t,(dst,(left,right)) in enumerate(program):
        state[dst]=15^(state[left]&state[right])
        for cell,value in enumerate(state):
            for index in range(4):
                taps|=((value>>index)&1)<<(12*index+3*t+cell)
    return taps,state[2]^6

def bits(mask):
    while mask:
        yield mask&-mask
        mask-=mask&-mask

def minimal(rows):
    # k contained in d makes d's requirement redundant for every nonnegative weight.
    keep=[]
    for d in sorted(set(rows),key=lambda n:(n.bit_count(),n)):
        if all(e&d!=e for e in keep):
            keep.append(d)
    return tuple(keep)

def plans(edges,allowed):
    # Every successful completion meets the first unsatisfied edge somewhere.
    @cache
    def fill(required):
        if not required:return frozenset({0})
        if not required[0]:return frozenset()
        ans=set()
        for tap in bits(required[0]):
            ans.update(tap|other for other in fill(tuple(d for d in required if not d&tap)))
        if not ans:return frozenset()
        price=min(m.bit_count()for m in ans)
        return frozenset(m for m in ans if m.bit_count()==price)
    return fill(minimal(d&allowed for d in edges))

def classify(data):
    winners=[w for w,(_,e) in enumerate(data) if not e]
    # One global condition and one for each proposed positive answer.
    for need in [0,1]:
        both={}
        for full in [0,1]:
            each={};counts=Counter()
            for centre in winners:
                counts0=Counter();entry={}
                for w,(trace,bad) in enumerate(data):
                    if not full and bad.bit_count()>1:continue
                    if not bad and (not need or w==centre):continue
                    d=trace^data[centre][0]
                    counts0[d]+=1
                    entry.setdefault(d,CODE*centre+w)
                local=minimal(counts0)
                both[full,centre]=local
                for d in local:
                    yield 1,full,need,centre,d,counts0[d],entry[d]
                    each.setdefault(d,entry[d])
                counts.update(counts0)
            edges=minimal(each)
            for d in edges:
                yield 1,full,need,0,d,counts[d],each[d]
            for off in [-1,11,23,35,47]:
                allowed=ALL if off<0 else ALL^(1<<off)
                for answer in plans(edges,allowed) or [0]:
                    yield 2,full,need,off+1,answer,answer.bit_count(),0
        # To retain a spurious twin the taps must avoid its entire difference set.
        for centre in winners:
            easy=both[0,centre]
            forced=set(both[1,centre])-set(easy)
            menu=set()
            for d in forced:
                menu.update(plans(easy,ALL^d))
            if not menu:continue
            size=min(m.bit_count()for m in menu)
            for m in menu:
                if m.bit_count()!=size:continue
                fake=[w for w,(t,e) in enumerate(data)if e and not ((t^data[centre][0])&m)]
                assert fake and all(data[w][1].bit_count()>1 for w in fake)
                yield 3,need,centre,m,0,len(fake),fake[0]

# Equal readings on a tap are 0. Unequal readings are 1.
def compare_sheets(data,xs,ys):
    cases={}
    for x,y in product(xs,ys):
        vector=data[x][0]^data[y][0]
        k=int(bool(data[x][1]))+2*int(bool(data[y][1]))
        yield 5,x,y,0,0,vector,k
        assert vector==cases.setdefault(k,vector)
    assert set(cases)==set(range(4)) and cases[0]==0
    # Add one labelled tap at a time. Count subsets with the specified three distances.
    states=Counter({(0,0,0,0):1})
    limits=Counter()
    for i in range(48):
        row=tuple((cases[k]>>i)&1 for k in (1,2,3))
        if any(row):
            assert sum(row)==2
            limits[row.index(0)]+=1
        extra=Counter()
        for (m,a,b,c),count in states.items():
            extra[m+1,a+row[0],b+row[1],c+row[2]]+=count
        states.update(extra)
    totals=Counter()
    for (m,*dist),count in states.items():totals[m,min(dist)]+=count
    assert sum(totals.values())==2**48
    for (m,d),count in totals.items():yield 6,m,d,0,0,count,0

    @cache
    def can(n,left,e,available):
        if left[0]<0 or max(left[1:])<0:return True
        if n==0:return False
        for i in range(3):
            if left[i+1]<0:continue
            need=left[0]+left[i+1]+e+1
            if need>n:return False
            if available and need>sum(available)-available[i]:return False
        for i in range(3):
            if available and not available[i]:continue
            rest=tuple(z-(j==i)for j,z in enumerate(available))
            if e and not can(n-1,left,e-1,rest):continue
            for agree in (False,True):
                lives=tuple(max(-1,a-((j in (0,i+1))!=agree))for j,a in enumerate(left))
                if not can(n-1,lives,e,rest):break
            else:return True
        return False

    for t,e in product(range(5),range(10)):
        for physical in (0,1):
            avail=tuple(limits[j]for j in range(3)) if physical else ()
            d=2*t+e+1
            if physical:
                length=min((m for m,b in totals if b>=d),default=0)
            else:
                length=min(a+b+c for a in range(d+1)for b in range(d+1)for c in range(d+1)
                           if min(a+b,b+c,c+a)>=d)
            # Querying all positions decides every physically distinguishable pair.
            ad=next((m for m in range(length+1)if can(m,(t,)*4,e,avail)),0)
            assert (ad==0)==(length==0)
            yield 7,physical,t,e,0,ad,length

def sheet_checks(rows):
    hist=Counter(a[0] for a in rows)
    prices={(p,t,e):(a,b)for k,p,t,e,_,a,b in rows if k==7}
    assert prices[0,3,1]==(10,12)and prices[1,3,1]==(12,12)
    assert prices[0,1,0]==prices[1,1,0]==(4,5)
    assert prices[1,3,0]==(10,11)
    assert sum(n for k,m,d,_,_,n,_ in rows if k==6 and m==2 and d>=1)==173
    assert sum(n for k,m,d,_,_,n,_ in rows if k==6 and m==5 and d>=3)==10540
    assert sum(n for k,m,d,_,_,n,_ in rows if k==6)==1<<48
    assert all((a==0)==(2*t+e>=9)for (p,t,e),(a,b) in prices.items()if p)
    print('PASS 40 sheet pairs, 173 clean comparison pairs and 10540 five-tap lists at one physical fault')
    print('Case counts',sorted(hist.items()))
    print('One blank after three possible errors. Fresh versus physical',prices[0,3,1],prices[1,3,1])

def build():
    check_origin()
    data=[execute(prog)for prog in product(MOVES,repeat=4)]
    for w,(v,e) in enumerate(data):
        yield 0,w,0,0,0,v,e
    yield from classify(data)
    matches=[[],[]]
    for i,q in enumerate(SHEETS):
        for w,(v,e) in enumerate(data):
            if all(((v>>j)&1)==int(bit)for j,bit in zip(q,'1111010111',strict=True)):
                matches[i].append(w)
                yield 4,i,w,0,0,v,e
    yield from compare_sheets(data,*matches)

def vm_control(rows):
    assert [r[:2]for r in rows[:CODE]]==[(0,j)for j in range(CODE)]
    assert (ROOT/'results/derived.txt').read_bytes()==stream([r for r in rows[CODE:] if r[0]<5])
    hits=Counter(r[-1]for r in rows[:CODE])
    assert [hits[v]for v in (0,1,2,4,8)]==[4,4930,516,516,616]
    assert [r[1]for r in rows[:CODE]if not r[-1]]==[76657,76766,79105,79324]
    assert rows[76657][-2]^rows[76656][-2]==1<<23
    print('PASS all 104976 traces. Counts by error mask',sorted(hits.items()))
    derived=rows[CODE:]
    sheet_checks(derived)
    for need in (0,1):
        masks=lambda full,c:{d for t,h,b,w,d,_,_ in derived if (t,h,b,w)==(1,full,need,c)}
        assert masks(0,0)==masks(1,0) and len(masks(0,0))==40+need
        print('Global minimal difference sets',need,len(masks(0,0)),'unchanged')
        for w in (76657,76766,79105,79324):
            local=[r for r in derived if r[:3]==(3,need,w)]
            assert len(local)==(49 if w in (76657,79105)else 0)
            assert all(r[3].bit_count()==10 for r in local)
            print('Anchor',w,'minimal set counts',len(masks(0,w)),len(masks(1,w)),
                  'shortest misleading sheets',len(local))
        for full,off in product([0,1],[0,12,24,36,48]):
            plans=[r for r in derived if r[:4]==(2,full,need,off)]
            k,cost={0:((1,4),(6,6)),48:((4,8),(24,9))}.get(off,((1,0),(1,0)))[need]
            assert len(plans)==k and all(r[5]==cost for r in plans)
    views=[{r[2]for r in derived if r[:2]==(4,i)}for i in [0,1]]
    assert list(map(len,views))==[10,4]and views[0]&views[1]=={76657}
    for i,v in enumerate(views):print('Matched',i,sorted(v))
    for n in [0,1]:
        for q in SHEETS:
            assert any(r[:4]==(3,n,76657,sum(1<<j for j in q))for r in derived)
    print('PASS 47 blocked. Four pass plans at eight taps. 24 identity plans at nine.')
    print('PASS 11,23,35 separately impossible. Same report X and Y, two bad programs 2318 and 88423.')

def control(rows):
    vm_control(rows)
    derived=rows[CODE:]
    assert stream([a for a in derived if a[0]>=5])==(ROOT/'results/comparisons.txt').read_bytes()
    assert set(r[6]for r in derived if r[0]==5)=={0,1,2,3}
    for kind,p,t,e,_,value,fixed in derived:
        if kind!=7:continue
        m=t+e
        d=t+1
        reserve=d//2 if not p else min(d//2,max(0,4-m))
        if not (p and d+m>9):
            assert value==m+2*d-reserve,(p,t,e)
            assert fixed==d+m+(d+m+1)//2
        else:
            assert value==fixed==0
    print('PASS all 100 timing and feasibility rows against the closed form.')

spec=dict(run='Room A · #005 · The last cell',date='27 Dec 2026',
 question='Can the inspector still trust the same questions when the program itself can fail?',
 scope='104,976 canonical four-write programs. Four ordered input pairs, 48 post-write cell probes. Fixed evidence, selected answer sheets and comparisons across two trusted sheets.',
 python='Evaluate all inputs as truth columns. Search remaining differences recursively. Track comparison distances by subset updates and ask whether each proposed depth suffices.',
 rust='Use the original WISP observer on individual runs. Keep only minimal rival masks while streaming. Split plans on the busiest tap. Minimize remaining cost over physical comparison counts.',
 shared='The address convention, four inputs, 48 cell positions, answer sheets and fault models. The comparisons require fresh faults or distinct positions as marked.',
 finding='All 106,585 rows match. The same globally sufficient fixed lists survive removing the promise, yet a local ten-answer certificate can fail.',
 breakdown='104,976 traces · 1,094 checklist records · 515 comparison records. The two identical ten-bit sheets have 10 and 4 possible programs, with 1 in common.',
 limits='The old arithmetic-to-XOR bridge concerns a fixed host convention. The machine model cannot establish which programs really ran, or whether two physical observations share a cause.',
 receipt='python3 -B check.py · results/Comparison.txt · results/derived.txt · results/comparisons.txt')
if __name__=='__main__':run(__file__,spec,build,control,5)
