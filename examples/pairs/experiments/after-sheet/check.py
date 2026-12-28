"""Observe a sheet, choose a guest or choose one bit after each earlier reply.
Python finds the minimum hitting list. Check CARD.md before comparing labels.
"""
from itertools import combinations,permutations
from collections import Counter,defaultdict
from functools import lru_cache
from pathlib import Path
from hashlib import sha256
import sys
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from compare import run
raw=(HERE/'visits.txt').read_bytes()
assert sha256(raw).hexdigest()=='31c6b9c7e8ea0e69f1a32472487b4516baf66880a06a9f5b43bbc19d6ddd44e4'
data=raw.decode('ascii').splitlines()
assert len(data)==442 and all(len(u)==21 and set(u)<={'0','1'} for u in data)
panel=[26,5,304,4,13,16,12]
sign=[''.join(data[g-1][t] for g in panel) for t in range(21)]
columns=[sum((v[t]=='0')<<j for j,v in enumerate(data)) for t in range(21)]
groups=defaultdict(list)
ALL=(1<<442)-1
def people(m):
    while m:
        v=m&-m
        yield v.bit_length()
        m-=v
for s in combinations(range(21),7):
    lost=ALL
    for t in s: lost&=columns[t]
    key=tuple(sign[t] for t in s)
    groups[key].append((s,lost))
mixed=[q for q in groups.values() if any(m for _,m in q) and any(not m for _,m in q)]
pairs=[(i,j) for i,j in combinations(range(21),2)if sign[i]==sign[j]]
def act(v,s):return sum((v[t]=='1')<<j for j,t in enumerate(s))
def code(v):return sum((v[i]!=v[j])<<h for h,(i,j) in enumerate(pairs))
reps={}
for j,v in enumerate(data,1):
    reps.setdefault(code(v),[]).append(j)
@lru_cache(None)
def solve(c):
    if not c:return ()
    m=min(c,key=int.bit_count)
    return min(((g,)+solve(tuple(q for q in c if not q>>(g-1)&1)) for g in people(m)),key=len)
def losses(s):
    z=set(s)
    if 0 not in z:return ()
    z.discard(0)
    return tuple(sorted(z))

def number(s):return sum(1<<i for i in s)
def print_id(s):return sum(int(sign[i][::-1],2)<<(7*j) for j,i in enumerate(s))
def prices(q,who):
    # Use all losses in branches that contain a win when names have to be
    # selected BEFORE the row. Minimize inside each such branch otherwise.
    branches={}
    for s,lost in q:branches.setdefault(act(data[who-1],s),set()).add(lost)
    required=set()
    costs=[]
    for w in branches.values():
        z=losses(w)
        required.update(z)
        costs.append(len(solve(z)))
    def packed(L):return sum(x<<(4*j)for j,x in enumerate(L))
    return (len(solve(tuple(sorted(required)))),max(costs),len(costs),
            packed(costs[:16]),packed(costs[16:]),sum(x>0 for x in costs))

def requirements(q):
    # Only a single occurrence of the three-way block can create a
    # dependence on another frame. Record the incompatible contexts.
    slots=[j for j,t in enumerate(q[0][0]) if 13<=t<=15]
    if len(slots)!=1:return 7,()
    j=slots[0]
    vectors=defaultdict(dict)
    for s,m in q:vectors[s[:j]+(-1,)+s[j+1:]][s[j]]=not m
    outliers=[]
    for k,d in vectors.items():
        assert set(d)=={13,14,15}
        for z in d:
            if list(d.values()).count(d[z])==1:outliers.append((k,z))
    diff={number(i for i in range(7)if a[i]!=b[i]) for (a,x),(b,y) in combinations(outliers,2) if x!=y}
    keep=tuple(sorted(z for z in diff if not any(v!=z and v&z==v for v in diff)))
    return j,keep

def failures(seq,clauses):
    order=[0]*7
    for j,p in enumerate(seq):order[p]=number(seq[:j])
    return sum(n for (p,asks),n in clauses.items() if any(z&order[p]==0 for z in asks))

def build():
    mask=(1<<64)-1
    clauses=Counter()
    for cell in groups.values():
        q=sorted(cell,key=lambda v:number(v[0]))
        rep=print_id(q[0][0])
        for s,lost in q:
            yield (0,number(s),rep,0,0,0,*(lost>>(64*j)&mask for j in range(7)),lost.bit_count())
        win=sum(not x for _,x in q)
        if not 0<win<len(q):
            yield (1,rep,0,0,0,0,len(q),win,0,0,0,0,0,0)
            continue
        base=len(solve(losses(x for s,x in q)))
        best=base
        late=base
        noCalls=0
        for k,g in reps.items():
            z=prices(q,g[0])
            yield (2,rep,k,0,0,0,g[0],len(g),*z)
            best=min(best,z[0]);late=min(late,z[1])
            if not z[0]:noCalls|=1<<k
        j,asks=requirements(q)
        if asks:clauses[j,asks]+=1
        fail=0
        if asks:
            for prior in range(128):
                if any(prior&u==0 for u in asks):fail|=1<<prior
        yield (1,rep,0,0,0,0,len(q),win,base,best,late,noCalls,fail&mask,fail>>64)
    for perm in permutations(range(7)):
        k=int(''.join(str(i+1)for i in perm))
        price=failures(perm,clauses)
        yield (3,k,0,0,0,0,price,int(price==0),
               sum(i>j for i,j in combinations(perm,2)),perm.index(6),0,0,0,0)
    for i,v in enumerate(data,1):
        yield (4,i,0,0,0,0,code(v),int(v[::-1],2),0,0,0,0,0,0)
    for (j,needs),k in clauses.items():
        yield (5,j,sum(t<<(7*i) for i,t in enumerate(needs)),0,0,0,k,len(needs),0,0,0,0,0,0)
def control(r):
    assert len(r)==297511 and all(len(z)==14 for z in r)
    albums,sheets,profiles,orders,who,patterns=[[z for z in r if z[0]==i]for i in range(6)]
    assert list(map(len,[albums,sheets,profiles,orders,who,patterns]))==[116280,27329,148397,5040,442,23]
    assert sum(z[13]==0 for z in albums)==17213
    assert sum(z[10]for z in profiles)==426979
    assert Counter(z[8] for z in sheets)=={0:22542,1:2101,2:1490,3:804,4:240,5:106,6:24,7:7,8:12,9:3}
    assert Counter(z[9:11]for z in sheets if z[8])=={(0,0):4630,(1,1):156,(2,1):1}
    assert {z[11].bit_length()-1 for z in sheets if z[11].bit_count()==1}=={47,55,59}
    assert all(z[11]&(1<<47|1<<55|1<<59)for z in sheets if z[11])
    assert [reps[i] for i in (47,55,59)]==[[71],[163],[147]]
    assert pairs==[(3,4),(10,11),(13,14),(13,15),(14,15),(19,20)]
    assert [max(row[i]for row in profiles if row[6]==147)for i in [8,9]]==[2,1]
    best=Counter()
    for z in profiles:best[z[6]]=max(best[z[6]],z[9])
    assert sorted(g for g in best if best[g]==1)==[71,147,163]
    assert sum(x[7] for x in orders)==15
    assert next(z[6]for z in orders if z[1]==1234567)==50
    assert next(z[6]for z in orders if z[1]==7654321)==113
    assert min((x[8],x[1])for x in orders if x[7])==(3,1237456)
    for z in orders:
        p=str(z[1]).index
        assert bool(z[7])==(p('2')<p('7')<p('4')<p('5')<p('6') and p('3')<p('4') and p('1')<p('5'))
    # Bind the tables and the three small proofs to direct roster calculations.
    script=(HERE/'roster.js').read_bytes()
    assert script.split(b'`')[1]==raw
    obligations=sorted({(x[1],(x[2]>>(7*k))&127)for x in patterns for k in range(x[7])})
    check_duties=[]
    for d in ('lean','rocq'):
        import re
        ext='.v' if d=='rocq' else '.lean'
        text=(HERE/d/('Order'+ext)).read_text(encoding='utf8')
        field=next(l for l in text.splitlines() if 'conditions :' in l)
        binding=[(int(frame),sum(1<<int(x)for x in re.split('[,;]',sources)))
                 for frame,sources in re.findall(r'\((\d),\[([0-6;,]+)\]\)',field)]
        assert obligations==binding
        check_duties.append(binding)
    assert len(check_duties[0])==16
    def cell(m):
        s=tuple(i-1 for i in m)
        return [(tuple(i+1 for i in p),tuple(people(z)))for p,z in groups[tuple(sign[t]for t in s)]]
    hard=cell([1,4,7,11,14,19,20])
    assert len(hard)==24
    for ticks,m in hard:
        x,u,y,v,e,w,g=ticks
        assert (x,y,w)==(1,7,19) and u in [4,5]and v in [11,12]and e in [14,15,16]and g in [20,21]
        if v==11:expected=() if e==14 or g==21 else (3,)
        elif e==14:expected=(32,) if u==4 else (32,127)
        elif e==15:expected=() if u==4 else (127,)
        else:expected=() if g==21 else (47,)
        assert m==expected
    nine=cell([1,4,7,8,11,14,20])
    assert {z[0]for _,z in nine if len(z)==1}=={i for _,z in nine for i in z}=={8,32,69,71,147,163,166,210,241}
    hub=(1,4,12,14,16,19,20)
    book=dict(cell(hub));assert not book[hub]
    for i,y,g in [(1,5,159),(2,11,98),(3,15,62),(4,15,247),(6,21,80)]:
        assert book[hub[:i]+(y,)+hub[i+1:]]==(g,)
    # The two bounds need not agree in general. A triangle of two-person
    # loss sets requires two calls although no two of its edges are disjoint.
    assert len(solve((3,5,6)))==2 and all(x&y for x,y in combinations((3,5,6),2))

card=dict(
    run='P18 · After the sheet',date='28 Dec 2026',
    question='When may a phone list depend on an earlier reply? Which fixed orders let one local bit per frame decide whether the album covers everyone?',
    scope='The frozen 442-person roster, original seven witnesses, all chronological sets of seven dates. Whole-album calls ask one guest. Extra guest rows and individual frame questions are separate models.',
    python='Group seven-date combinations by original printout. Recursively find minimum hitting lists. For a triple of possible times compare the odd verdicts in every context to derive required earlier frames.',
    rust='Scan date masks and each guest’s calendar. Maximize the number of disjoint loss sets to force distinct calls. Try each of three local readers against every still indistinguishable winning and losing pair.',
    shared='Exact date words and panel, fixed calendar, no errors, alphabet, admissible context, menu reduction, question cost and order. The compiled statements are abstract or finite controls. The roster census is an executable result.',
    finding='Nine whole-album calls suffice after the sheet. Reading guest 147 before choosing whom to call reduces the maximum to one. With frame-local bits the final frame can be read ahead of the fourth. Exactly 15 common orders always work.',
    breakdown='297511 records. 116280 albums, 27329 sheets, 148397 sheet and guest-pattern comparisons including 426979 answer branches, 5040 orders, 442 guest encodings and 23 types of timing constraint.',
    limits='Python and Rust bound the same price from opposite sides. Disjoint losses need not attain the phone price on other rosters. Random errors, device trials and the general photograph theorem are outside the comparison.',
    receipt='python3 -B check.py · CARD.md · inputs.json · ORDER.md')

if __name__=='__main__':run(__file__,card,build,control,6)
