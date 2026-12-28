"""Construct complete Boolean readers. For ten trials, compare the
signatures of every essential pair rule up to complement. Use no estimates."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import sys,hashlib
K=Path(__file__).resolve().parent
sys.path.insert(0,str(K.parent))
sys.path.insert(0,str(K))
from compare import run
assert hashlib.sha256((K/'timing.py').read_bytes()).hexdigest()=='103f6a614e61030c6a610d3f9b7cddab2c0c9673adeadb8dc28f358ec9904e95'
from timing import audit

SUITES=[[0,240,142,109,91,183,197,153,86,234,60],
        [0,240,206,61,171,87,133,217,182,26,108]]
def bit(x,i):return x>>i&1
def pack(values):return sum(int(x)<<j for j,x in enumerate(values))
def read(i,j,t,x):return bit(t,bit(x,i)+2*bit(x,j))
def tables():
    seen={}
    truths={}
    for i,j in combinations(range(8),2):
        for table in range(16):
            k=16*(8*i+j)+table
            word=pack(read(i,j,table,x)for x in range(256))
            canonical=seen.setdefault(word,k)
            if k==canonical:truths[k]=word
            a,b=[pack(bit(word,x)for x in row)for row in SUITES]
            yield 0,i,j,table,0,0,canonical,word.bit_count(),a,b,a&63,b&63
    assert len(truths)==298
    sig=[{k:pack(bit(w,x)for x in row)for k,w in truths.items()}for row in SUITES]
    for u,v in combinations(truths,2):
        gap=truths[u]^truths[v]
        a,b=[t[u]^t[v] for t in sig]
        yield 1,u,v,0,0,0,gap.bit_count(),(gap&-gap).bit_length()-1,a,b,(a&-a).bit_length(),(b&-b).bit_length()
    for s,t in enumerate(sig):
        for mask in range(2048):
            bins=Counter((x&mask)for x in t.values())
            flat=sum(bins[x]for x in {0,mask})-2
            ties=sum(n*(n-1)//2 for n in bins.values())
            yield 2,s,mask,0,0,0,mask.bit_count(),flat,ties,len(bins),max(bins.values()),int(flat==0)
# In a ten-test table changing a column's polarity does not affect resolution.
# Orient a balanced column to exclude row 9. Number the ten trial rows as K5 edges.
PAIR=list(combinations(range(5),2))
STAR=[pack(i in e for e in PAIR)for i in range(5)]
OPT=[x for x in range(512)if x.bit_count()==5]
def distinct(cols):
    patterns={0}
    for x in cols:patterns.add(min(x,1023-x))
    for a,b in combinations(cols,2):
        masks=(a&b,a&~b,b&~a,a|b,a^b)
        patterns.update(min(x,x^1023)for x in masks)
    n=len(cols)
    return len(patterns)==1+n+5*n*(n-1)//2
def census():
    for k in range(2,6):
        start=STAR[:k]
        points=[a for a in OPT if distinct(start+[a])]
        graph={a:set()for a in points}
        for i,a in enumerate(OPT):
            for b in OPT[i:]:
                valid=a in points if a==b else a in points and b in points and distinct(start+[a,b])
                if valid and a!=b:graph[a].add(b)
                yield 3,k,a,b,0,0,int(a in points),int(b in points),int(valid),8-k,(a&b).bit_count(),(a^b).bit_count()
        nums=Counter()
        def walk(left,n):
            nums[n]+=1
            for a in left:walk(left&graph[a],n+1)
        walk(set(points),0)
        for n in range(9):yield 4,k,n,0,0,0,nums[n],len(points),nums[2],max(nums),8-k,int(nums[8-k]>0)
def build():
    yield from tables()
    yield from census()
def control(rows):
    count=Counter(r[0]for r in rows)
    print('Stages',sorted(count.items()))
    assert count=={0:448,1:44253,2:4096,3:32004,4:36}
    for s,suite in enumerate(SUITES):
        subsets=[r for r in rows if r[0]==2 and r[1]==s]
        six=subsets[63];full=subsets[-1]
        assert six[7]==0 and min(r[6]for r in subsets if not r[7])==6
        assert [r[2]for r in subsets if r[8]==0]==[2047]
        print('PASS schedule',s,'six-run classes',six[9],'tied pairs',six[8],'eleven-run classes',full[9])
        print('Testing subsets',sum(r[7]==0 for r in subsets),'of 2048 force a constant. One separates every pair.')
        assert all((r[8+s]>0 and 1<=r[10+s]<=11)for r in rows if r[0]==1)
    for r in rows:
        if r[0]==4 and r[2]==0:
            assert r[9]==[4,3,3,1][r[1]-2] and not r[11]
            print('PASS',r[1],'small columns, need',r[10],'balanced, largest candidate clique',r[9])
    sample=SUITES[0]
    f=lambda x:bit(x,0)|bit(x,1)
    g=lambda x:bit(x,0)|bit(x,2)
    assert all(f(x)==g(x)for x in sample[:6])and f(2)!=g(2)
    assert next(x for x in sample if f(x)!=g(x))in sample[6:]
    print('CONTROL OR 0/1 and OR 0/2 tie through six. Byte 2 separates. First added witness',next(x for x in sample if f(x)!=g(x)))
    a=lambda x:bit(x,2) if bit(x,1) else 1-bit(x,4)
    b=lambda x:bit(x,2) if bit(x,0) else 1-bit(x,5)
    assert all(a(x)==b(x) for x in sample)and a(1)!=b(1)
    print('CONTROL the two adaptive readers agree on eleven and disagree at 1.')
    # A timing check compares actions before the payload arrives, not the final output.
    def traces(rule,xs):
        return [dict(name=str(x),known='same start',steps=[[rule(x),x]],result='done') for x in xs]
    for r in rows:
        if r[0]==0 and r[6]==16*(8*r[1]+r[2])+r[3]:
            scan=audit(traces(lambda x:read(r[1],r[2],r[3],x),sample[:6]))
            assert scan['ok']==(r[7] in (0,256))
    pair=lambda x:bit(x,0)&bit(x,1)
    assert audit(traces(pair,[0]+[1<<i for i in range(8)]))['ok']
    assert not audit(traces(pair,sample[:6]))['ok']
    assert audit(traces(lambda x:int((x&7)==1),sample[:6]))['ok']
    assert not audit(traces(lambda x:int((x&7)==1),[0,1]))['ok']
    print('PASS original timing reader on 298 distinct early rules. Nine single-change rows miss AND(0,1).')
    print('CONTROL six miss a three-lead trigger on 001. One omitted pattern changes the answer.')
card=dict(run='P11 × Gen 1 #001 · Late leads',date='28 Dec 2026',
 question='How many test worlds make a constant action meaningful? Can the same worlds certify two different readers agree?',
 scope='Eight independently variable Boolean leads. The visible history is held fixed. Arbitrary one-bit actions on at most two fixed lead positions per reader. The constant test also covers local two-bit certificates.',
 python='Enumerate the complete 256-byte behavior. Use output signatures to test candidate columns and count mutually compatible groups. Run the unchanged scanner audit.',
 rust='Classify reader names algebraically, compute bit-packed responses and test compatibility by connected components of sampled view graphs.',
 shared='Eight-lead input domain, pair conventions, two proposed test schedules, definition of an early action and the ten-run reduction described in TEN.md.',
 finding='Six trials force constancy but leave 876 pairs tied. Five further trials distinguish all 298 functions. A different pair chosen per input invalidates that last transfer.',
 breakdown='448 names, 44,253 reader pairs, 4,096 test subsets, 32,004 individual or paired candidates and 36 counts of compatible groups.',
 limits='The paired proofs establish the six-run minimum, eleven-run sufficiency, handoff rules and controls. Excluding ten uses a human reduction and finite two-program checks. No physical instrument is certified.',
 receipt='python3 -B check.py · inputs.json · CARD.md')
if __name__=='__main__':run(__file__,card,build,control,6)
