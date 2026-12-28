"""Delete occupied slices. Actually run the procedure with a specified
burned address and group the resulting histories by their entire transcript."""
from collections import Counter,defaultdict
from itertools import combinations
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from compare import run
def truth(i,b):
    a=(1,16,32)[i]
    r=[x for x in range(66) if x not in (a,65-a)]
    return set(r[:b]+r[b+17:])
def scan(ask):
    a,b=ask(16),ask(49)
    if not a and not b:return 1
    if a and b:
        l=ask(1)
        if l==ask(64):return 2 if l else 0
        lo,hi=0,14
        while lo<hi:
            k=(lo+hi+1)//2
            large=(not ask(34+k))if k%2 else ask(16+k)
            if large:lo=k
            else:hi=k-1
        return 2*(lo%2)
    def q(x):return ask(65-x if a else x)
    l=q(33)
    if l!=q(64):return 0 if l else 2
    if q(18):return 0 if q(32)else 2
    return 2 if q(1) else 0

def group(s):return 2*int(16 in s)+int(49 in s)
def key(w,p):
    return (w,len(p),sum(j*67**i for i,(j,b)in enumerate(p)),sum(int(b)<<i for i,(j,b)in enumerate(p)))
fixed={1,32,33,64,*range(18,32,2),*range(35,49,2)}
menus=[set(),{33,64,18,32,1},{32,1,47,33,64},fixed-{32,33}]
def build():
    nxt={}
    occ=Counter()
    cases=defaultdict(set)
    shots=[]
    eligible=[w for w in range(67)if w not in (16,49)]
    histories=[(i,b,truth(i,b))for i in range(3)for b in range(48)]
    for i,b,s in histories:
        for w in eligible:
            path=[]
            def ask(j):
                v=(j in s)^(w==j)
                if j not in (16,49):path.append((j,v))
                return v
            out=scan(ask)
            assert i==out and len(path)==len(set(j for j,v in path))
            for k in range(len(path)+1):
                a=key(group(s),path[:k])
                follow=path[k][0]if k<len(path)else 66+out
                assert nxt.setdefault(a,follow)==follow
                occ[a]+=1
                cases[a].add(48*i+b)
            shots.append((i,b,w,a,out))
    for i,b,w,a,out in shots:yield 0,i,b,w,0,0,*a,out,len(cases[a])
    for a,v in cases.items():
        yield 1,*a,0,sum(1<<i for i in {z//48 for z in v}),min(v),max(v),len(v),occ[a],nxt[a]
    for (i,b,s),(j,c,t)in combinations(histories,2):
        if i==j or group(s)!=group(t):continue
        d=s^t
        m=sum(1<<x for x in d)
        yield 2,i,b,j,c,0,group(s),m&0xffffffff,(m>>32)&0xffffffff,m>>64,len(d&fixed),len(d&menus[group(s)])
def control(rows):
    print('Stages',sorted(Counter(p[0] for p in rows).items()))
    shots=[p for p in rows if p[0]==0]
    nodes=[p for p in rows if p[0]==1]
    pairs=[p for p in rows if p[0]==2]
    assert len(shots)==9360 and len(pairs)==768
    assert [max(p[7]for p in shots if p[6]==j)for j in range(4)]==[0,4,4,6]
    assert all(p[1]==p[10]for p in shots)
    print('PASS all delivered transcripts and labels. Ordinary depth',sorted(Counter(p[7]for p in shots).items()))
    leaves=[p for p in nodes if p[11]>=66]
    assert sum(p[10]for p in leaves)==9360 and len(leaves)==53
    assert all(p[6]==(1<<(p[11]-66)) for p in leaves)
    print('PASS leaf count',len(leaves),'histories per leaf',sorted(Counter(p[9] for p in leaves).items()))
    print('Same final transcript, distinct starts possible at',sum(p[9]>1 for p in leaves),'leaves.')
    assert all(min(p[-2:])>=3 for p in pairs)
    for k,want in enumerate([0,5,5,16]):
        if not k:continue
        differences={frozenset(x for x in range(66)if ((p[7]+(p[8]<<32)+(p[9]<<64))>>x)&1)for p in pairs if p[6]==k}
        assert len(menus[k])==want
        if k==3:
            assert all({1,64,j,j+1} in differences for start in (17,34)for j in range(start,start+14))
        else:
            early={frozenset((x if k==1 else 65-x)for x in s) for s in differences}
            assert all({32,33,64,x}in early for x in (0,1,17,18))
            assert all({1,33,64,x}in early for x in (15,34))
            assert any((s&{1,32,33,64})=={33,64}for s in early)
        print('PASS fixed after protected branch',k,'positions',want,'including lower witnesses')
    # Each individual threshold on the chosen alternating family.
    states=[truth(2*(x%2),16+x)for x in range(15)]
    for k in range(1,15):
        g=34+k if k%2 else 16+k
        assert states[k-1]^states[k]=={1,64,g-1,g}
    print('PASS fifteen real histories and fourteen boundaries, two physical addresses per boundary.')
    # A second independent fault can produce a valid transcript of another letter.
    seen={p[6:10]:p[1]for p in shots}
    s=truth(0,16)
    path=[]
    def faulty(j):
        v=(j in s)^(j in (1,64))
        if j not in (16,49):path.append((j,v))
        return v
    out=scan(faulty)
    assert out==2 and seen[key(group(s),path)]==2
    print('CONTROL both addresses 1 and 64 wrong on A16. Record looks exactly like C. Two faults exceed the allowance.')
card=dict(run='Gen 1 #064 · Which question next?',date='28 Dec 2026',
 question='How many ordinary questions do we need if we listen to earlier answers before choosing the next address?',
 scope='Three pairs of holes and a cut of 17 occupied places. Read 16 and 49 truthfully first. At most one other address may be permanently wrong. Recover the letter.',
 python='Delete occupied list slices. Run a comparison search on every possible fault and group actual transcripts.',
 rust='Use occupied ranks. Traverse a tree built from ordered cuts. Work back from each transcript by allowing one discrepancy on unseen fault locations.',
 shared='The original three rows, trusted addresses, one permanent fault, requested letter and proposed strategies. Protected inputs are free in the ordinary budgets.',
 finding='18 ordinary questions fixed beforehand, 16 if the list may depend only on the protected answers, and 6 fully adaptive. At worst eight queries including the protected two.',
 breakdown='9,360 trial histories, every reachable ordinary prefix, and 768 pairs of different letters tied on the protected answers.',
 limits='Lean and Rocq prove the 18 and 6 optima with branchwise adaptive prices. The four fixed lists after the trusted replies use a separate paper proof and finite controls. A verified letter need not identify a cut start.',
 receipt='python3 -B check.py · inputs.json · CARD.md')
if __name__=='__main__':run(__file__,card,build,control,6)
