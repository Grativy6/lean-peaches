"""Enumerate complete truth functions and refine the observed classes.
Find all fixed four-test extensions by intersecting the remaining demands."""
from itertools import combinations,product
from collections import Counter,defaultdict
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
from compare import run
S=[0,240,142,109,91,183,197,153,86,234,60]
T=[0,240,206,61,171,87,133,217,182,26,108]
U=(1<<256)-1
X=[sum(((v>>i)&1)<<v for v in range(256))for i in range(8)]
def world(n):
    return sum(1<<i for i in n)
def lib():
    out=defaultdict(list)
    for i in range(8):
        rest=[0,U]+[w for j in range(8)if j!=i for w in [X[j],U^X[j]]]
        for a,b in product(range(16),repeat=2):
            out[((~X[i])&rest[a])|(X[i]&rest[b])].append((i,a,b))
    return out
F=lib()

def label(w):
    i,a,b=F[w][0]
    return 256*i+16*a+b
def cut(y,tests):return sum((y>>t&1)<<j for j,t in enumerate(tests))
def bits(m):
    while m:
        t=m&-m
        yield t.bit_length()-1
        m-=t
def possible(sample):
    groups=defaultdict(list)
    for w in F:groups[cut(w,sample)].append(w)
    return groups
def resolves(xs,tests):return len({f&world(tests)for f in xs})==len(xs)
def pair_indices(i,j):return i*(511-i)//2+j-i-1
# Fixed programs contain four distinct new positions; repeats cannot
# distinguish an unresolved pair. Check every triple for failure too.
def additions(demands,tested):
    covered={x:sum((d>>x&1)<<i for i,d in enumerate(demands))for x in range(256)}
    allflags=(1<<len(demands))-1
    for i,j in combinations(range(256),2):
        remaining=allflags&~(covered[i]|covered[j])
        for k in range(j+1,256):
            left=remaining&~covered[k]
            assert left,'three already distinguish'
            if i in tested or j in tested or k in tested:continue
            common=U^((1<<(k+1))-1)
            while left and common:
                a=left&-left
                common&=demands[a.bit_length()-1]
                left-=a
            for z in bits(common):yield (i,j,k,z)

def run_sheet(s,sample,bonus,menu):
    bucket=possible(sample)
    assert len(F)==1642 and len(bucket)==874
    for w,names in F.items():
        sig=cut(w,sample)
        for i,a,b in names:
            yield (0,s,i,a,b,0,label(w),len(names),sig,len(bucket[sig]),(w>>bonus)&1,w.bit_count())
    for k in range(2048):
        group=bucket.get(k,[])
        codes=[label(w)for w in group]+[2048]*(3-len(group))
        ok=sum(1<<j for j,tests in enumerate(menu)if resolves(group,tests))
        assert ok
        yield 1,s,k,0,0,0,len(group),*codes,ok,int(k.bit_count()%3==2)
    # Complementary answer patterns induce identical constraints. Keep
    # the groups whose first answer is zero, and quotient by negation.
    groups=sorted((k,g)for k,g in bucket.items()if k%2==0 and len(g)>1)
    demands=sorted({a^b for _,g in groups for a,b in combinations(g,2)})
    assert len(demands)==480
    need=[sum(1<<demands.index(a^b)for a,b in combinations(g,2))for _,g in groups]
    touches=[sum(((d>>i)&1)<<j for j,d in enumerate(demands))for i in range(256)]
    split2=[f for f in need if f.bit_count()==1]
    split3=[f for f in need if f.bit_count()==3]
    singles=sum(split2)
    assert singles.bit_count()==192 and len(split3)==96 and sum(need)==(1<<480)-1
    plans=[]
    for i,j in combinations(range(256),2):
        x,y=touches[i],touches[j]
        hit=x|y
        plans.append(hit)
        yield (2,s,i,j,0,0,x.bit_count(),y.bit_count(),hit.bit_count(),
               (hit&singles).bit_count(),sum(hit&f==f for f in split3),(x&y).bit_count())
    possible_masks=[]
    for q in need:
        # One low bit per byte is enough for fast set intersections.
        possible_masks.append(int.from_bytes(bytes(int(z&q==q)for z in plans),'little'))
    for m in range(2048):
        trial=defaultdict(list)
        for i,(k,g) in enumerate(groups):
            p=min(k&m,(2047-k)&m)
            trial[p].append(i)
        fail=2048
        for p in sorted(trial):
            vals=trial[p]
            a=possible_masks[vals[0]]
            for v in vals[1:]:
                a &= possible_masks[v]
                if not a:break
            if not a:
                fail=p;break
        yield (3,s,m,0,0,0,m.bit_count(),len(trial),max(map(len,trial.values())),
            int(fail==2048),fail,int(m&(m+1)==0))
    for i,j,k,l in additions(demands,set(sample)):
        missing=[]
        for a,b,c,d in [(i,j,k,l),(i,k,j,l),(i,l,j,k)]:
            p,q=plans[pair_indices(a,b)],plans[pair_indices(c,d)]
            assert p|q==(1<<480)-1
            missing.append(sum(x&p!=x and x&q!=x for x in split3))
        yield 4,s,i,j,k,l,*missing,*(sum(d in [i,j,k,l] for d in menu[t]) for t in range(3))
    for x,z in enumerate(touches):
        m=(z&singles).bit_count()
        n=sum(bool(z&q)for q in split3)
        assert z.bit_count()==m+2*n
        yield 5,s,x,0,0,0,m,n,z.bit_count(),int(not z),int(x in sample),int(x==bonus)
def build():
    yield from run_sheet(0,S,35,[(15,21),(58,146),(164,169)])
    yield from run_sheet(1,T,99,[(38,15),(194,147),(255,122)])
def control(rows):
    print('Stages',sorted(Counter(r[0]for r in rows).items()))
    assert Counter(r[0]for r in rows)=={0:4096,1:4096,2:65280,3:4096,4:32,5:512}
    assert len(rows)==78112
    for s,sample,bonus in [(0,S,35),(1,T,99)]:
        blocks=[[r for r in rows if r[:2]==(k,s)]for k in range(6)]
        names,bins,pairs,masks,fours,singles=blocks
        assert len(set(x[6]for x in names))==1642
        assert Counter(x[6] for x in bins)=={0:1174,1:298,2:384,3:192}
        assert all((x[7]>1)==(x[9]==1) for x in names)
        assert all(x[10]==bins[x[8]][11] and x[8].bit_count()%3!=1 for x in names)
        assert all(x[10] for x in bins)
        assert {x[2]for x in singles if x[9]}==set(sample+[bonus])
        assert sum(x[8]for x in singles)==480*96
        assert Counter(x[11] for x in names if x[6]==256*x[2]+16*x[3]+x[4])=={0:1,256:1,64:112,192:112,128:1416}
        print('PASS suite',s,'298 singletons, 384 pairs, 192 triples. One free byte',bonus)
        assert len(fours)==16 and all(x[6:9]==(24,24,24)for x in fours)
        programs={tuple(r[2:6])for r in fours}
        points=sorted({x for q in programs for x in q})
        choices=[(a,b)for a,b in combinations(points,2)if not any(a in q and b in q for q in programs)]
        assert len(points)==8 and len(choices)==4
        assert programs=={tuple(sorted(q))for q in product(*choices)}
        print('PASS all fixed additions in four pairs',choices)
        # Two messages of size two would have to give a winning four in the union.
        print('PASS every partition of every winning four into two pairs misses exactly 24 complementary triples.')
        assert all(x[9]+x[10]<288 for x in pairs)
        h=[x[2]for x in masks if x[9]]
        minima=[x for x in h if x.bit_count()==min(i.bit_count()for i in h)]
        assert (len(h),len(minima),min(i.bit_count()for i in h),min(i for i in range(12)if (1<<i)-1 in h))==(554,22,6,7)
        print('PASS raw replies, 554 valid masks, 22 minimum six-bit masks, first at prefix seven. First six-set',list(bits(minima[0])))
    perm=(3,6,2,1,7,4,5,0)
    convert=lambda x:171^sum(((x>>j)&1)<<i for i,j in enumerate(perm))
    assert set(map(convert,S))==set(T)and convert(35)==99
    print('PASS relabeling and polarity changes send suite A and byte 35 to suite B and byte 99.')
    # Outside the premise. Keep everything else off and fire only on
    # leads 0, 2 and 3 exactly 1, 0 and 0.
    sig=lambda x:int((x&13)==1)
    assert all(not sig(x) for x in S) and sig(35)
    print('CONTROL three-lead trigger ties constant zero on the original eleven, disagrees at 35.')
card=dict(run='P11 × #001 · Which lead comes second?',date='28 Dec 2026',
 question='Keep the earlier eleven. How many extra trials let two readers choose their second lead after seeing the first bit?',
 scope='Eight independent Boolean leads. Reader depth two, deterministic, one-bit output. Same fixed original eleven. Choose additional tests as a single list before or after seeing that transcript.',
 python='Build complete 256-bit behavior, intersect missed demands over triples, and classify transcript masks by groups of still viable test pairs.',
 rust='Normalize by essential inputs, compute behavior on just those inputs, then intersect precomputed pair tables to find fixed completions. Rebuild projection classes and menu coverage.',
 shared='The two earlier eleven-byte templates, branch order, canonical names, menu proposals and known input model. Neither program assumes those templates were optimal for switching readers.',
 finding='Four fixed additions, or two chosen with feedback. A three-way menu suffices. For suite A only byte 35 beyond the eleven is universally determined. A fixed-pair reader is already unique.',
 breakdown='Two suites, 78,112 records. 4,096 names, 4,096 possible transcripts, 65,280 trial pairs, 4,096 clue masks, 32 fixed extensions, 512 single inputs.',
 limits='Paired proof covers the named first suite, including lower bounds on additions. Exact counts of fixed completions, menu minimum, raw bit prices and second-suite statistics use additional finite arguments. No global minimum from scratch.',
 receipt='python3 -B check.py · CARD.md · inputs.json')
if __name__=='__main__':run(__file__,card,build,control,6)
