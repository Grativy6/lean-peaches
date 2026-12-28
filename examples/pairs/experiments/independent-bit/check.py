"""Explicit shared transcripts for ten rows. Normalized column classes for the four starts."""
from pathlib import Path
import re,itertools,hashlib,sys
from math import comb
from functools import lru_cache
sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
from compare import run
K=Path(__file__).resolve().parent
def digest(f):return hashlib.sha256(f.read_bytes()).hexdigest()
assert digest(K/'OtherFortyThree.terms')=='ab8d5815d214c2a1692e92f8c9b3f24118974d2dccbeafc1812338302e5266c4'
assert digest(K/'LastThree.terms')=='3a7518ea2987d35d6500dadb89c39ea881130f63cd6ff5f12335e9ee3477ad07'
starts=list(map(int,re.findall(r'@@ (?:Reference|Base|One|Five) : Nat\nasN (\d+)',(K/'OtherFortyThree.terms').read_text())))
assert len(starts)==4
def different(x,y):return [j for j in range(139) if (x^y)>>j&1]
donors=different(starts[0],starts[1])
for name,pattern in [('lean/Sensor.lean',r'def donors : List Nat := \[([^\]]+)\]'),('rocq/Sensor.v',r'Definition donors:=\[([^\]]+)\]')]:
    assert list(map(int,re.findall('[0-9]+',re.search(pattern,(K/name).read_text()).group(1))))==donors
assert all(z<2**139 for z in starts)
for j in range(139):
    shape=tuple((x^starts[0])>>j&1 for x in starts)
    kind=0 if j in donors else 1 if j==136 else 2 if j==138 else 3
    assert shape==tuple(int(k>kind) for k in range(4))
# This finite range is a control. Global completeness comes from Gen 1 #053.
cases=sorted((n,k) for k in range(2,10) for n in range(k+1,91)
             if sum(comb(n,i) for i in range(k+1)).bit_count()==1)
values=[n for n,k in cases];labels=[k for n,k in cases]
assert values==[5,7,9,11,13,15,17,19,23,90]

def subsets(xs,b):
    for t in range(min(b,len(xs))+1):
        for q in itertools.combinations(xs,t):yield sum(1<<i for i in q)
@lru_cache(None)
def readings(mask,bits,t,e):
    out=set();used=[i for i in range(7) if mask>>i&1]
    for blank in subsets(used,e):
        left=[i for i in used if not blank>>i&1]
        for errors in subsets(left,t):
            out.add(((bits^errors)&~blank)|(blank<<7))
    return out
def first(s,u,t,e,targets):
    for i,j in itertools.combinations(range(10),2):
        if targets[i]==targets[j] or (values[i]^values[j])&s:continue
        if not readings(u,values[i]&u,t,e).isdisjoint(readings(u,values[j]&u,t,e)):
            return 100*i+j
    return 0
def cover(bits,budget):
    # Starting with a disagreement, erase it or spend a fault in one of
    # two histories. Only the number needed matters when no trusted bit differs.
    return 2 not in bits and bits.count(1)<=budget
def four(yes,no,m,h,t,e):
    choices=[2]*yes+[1]*no
    for i,j,lst in [(0,1,choices),(0,2,choices+[m]),(1,3,[m,h]),(2,3,[h])]:
        if cover(lst,2*t+e):return 100*i+j
    return 0
def build():
    for plan in itertools.product(range(3),repeat=7):
        code=sum(3**i*q for i,q in enumerate(plan))
        mask=lambda z:sum(1<<i for i,q in enumerate(plan) if q==z)
        s,u=mask(2),mask(1)
        for row,t,e in itertools.product(range(2),range(3),range(3)):
            yield row,code,0,0,0,t,e,first(s,u,t,e,values if row else labels)
    for y in range(2):
        for n,m,h,t,e in itertools.product(range(30-y),range(3),range(3),range(16),range(3)):
            yield 2,y,n,m,h,t,e,four(y,n,m,h,t,e)
def control(rows):
    assert len(rows)==64854
    for kind,a,b,c,d,t,e,w in rows:
        if kind==2:
            assert (w==0)==((d==2 or d==1 and t==e==0) and (a>0 or b>2*t+e))
        else:
            state=[a//3**i%3 for i in range(7)]
            sets=[[1],[2],[3],[4]if kind else [0,4,6]]
            assert (w==0)==all(2 in [state[i]for i in k] or sum(state[i]==1 for i in k)>2*t+e for k in sets)
    assert first(14,81,1,0,labels)==0 and first(14,81,1,0,values)>0
    assert four(0,1,0,2,1,0)!=0 and four(0,3,0,2,1,0)==0
    assert four(0,29,0,2,14,0)==0 and four(0,29,0,2,14,1)!=0
    print('PASS 2187 physical policies on seven positions, two targets, nine budgets each')
    print('PASS 25488 representative plans and budgets on the four starts, including errors 14 with zero or one blank')
    print('PASS normalized all 139 binary positions; 29 equivalent partner positions',donors)
    print('CONTROL 7 and 23 name the same limit. 11 and 90 disagree on 0,4,6.')
    print('CONTROL one reading of 85 copied three times fails. Physical 85,86,87 and trusted 138 suffice at one fault.')
card=dict(run='Gen 1 · 053 × 150 · Ask a different position',date='27 Dec 2026',
 question='Which decisions survive repeatedly reading a permanently bad position?',
 scope='Ten classified rows, four Gen 1 starts. Fixed assignments of trusted, ordinary or unused positions. Error and erasure budgets on distinct ordinary positions.',
 python='Recover ten rows by subset sums and generate actual shared transcripts. For block starts use the normalized column classes after validating every raw bit.',
 rust='Use the ten given rows. Read all four unbounded decimal starts digit by digit. Compare actual differences position by position and charge an erasure or two-sided error budget.',
 shared='Original classifications as premises, least significant bit numbered zero, a fault counted once per physical source and a separate trusted path.',
 finding='Three trusted readings can protect the limit with one bad sensor. Naming the row requires four.',
 breakdown='39,366 ten-row comparisons. 25,488 four-start comparisons. Every recorded losing plan includes the first rival pair.',
 limits='A mathematical channel model. The candidate sets and their decisions are fixed. Trust and physical independence must be established outside the reader.',
 receipt='python3 -B check.py · inputs.json · CARD.md')
if __name__=='__main__':run(__file__,card,build,control,7)
