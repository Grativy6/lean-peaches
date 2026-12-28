"""Replay the proof inputs from their histograms. Rust independently reads the 126 raw positions."""
from pathlib import Path
from hashlib import sha256
from fractions import Fraction as F
from itertools import product
import ast,sys,json
K=Path(__file__).resolve().parent
sys.path.insert(0,str(K.parent))
from compare import run
def pinned(f,h):
    b=(K/f).read_bytes()
    assert sha256(b).hexdigest()==h
    return b.decode()
def table():
    pin=pinned('votes.txt','f8f9c271bd2d20130cf27f5006931aca9992a111b6c66f16a1a2ecc6d5e92693')
    assert len(pin.splitlines())==126
    lean=pinned('lean/RadioInput.lean','04934ab592b8524fcffc5cb0ba4432a576087452a8de4e620f854143bb228029')
    rocq=pinned('rocq/RadioInput.v','6acd5ff4e6421cce3d73729a07d7ff14bd13ea4624243b021d6ac5014dd503e6')
    hist=ast.literal_eval(lean.split('def windows :')[1].split(':=')[1].split('-- Every')[0].strip())
    text=rocq.split('Definition rows :')[1].split(':=')[1].split('].')[0]+']'
    assert hist==[(n,x,y)for n,(x,y)in ast.literal_eval(text.replace(';',','))]
    assert len(hist)==86 and sum(r[0]for r in hist)==126
    def pairs(b):
        assert len(b)>0 and min(b)>0 and sum(b)==20
        return (400-sum(m*m for m in b))//2
    return [(n,pairs(x),pairs(y))for n,x,y in hist]

def build():
    ts=table()
    def contribution(n,a,b):return a,(n-1)*a,b,(n-1)*b
    x=[sum(v) for v in zip(*(contribution(*t)for t in ts))]
    assert x==[1111,0,981,684]
    yield (0,0,0,0,0,*x)
    for i,(n,a,b) in enumerate(ts,1):
        for op in (1,2):
            debit=contribution(n,a,b) if op==2 or n==1 else (0,a,0,b)
            yield (op,i,n,a,b,*(k-v for k,v in zip(x,debit)))

def control(rows):
    prices=[{}, {}, {}]
    for mode,i,q,a,b,p,r,s,t in rows:
        assert t>r==0
        prices[mode][i]=F(p-s,t-r)
    for mode in (0,1,2):
        ceiling=max(prices[mode].values())
        tight=[k for k,v in prices[mode].items()if v==ceiling]
        assert (ceiling,tight)==[(F(65,342),[0]),(F(181,684),[4,40]),(F(25,49),[21])][mode]
        print('PASS',mode,'highest tie',str(ceiling),'contexts',tight)
    assert min(prices[1].values())==min(prices[2].values())==F(-13,684)
    assert prices[1][3]<0 and prices[2][3]<0
    assert max(prices[1].values())<F(1,3)<prices[2][21]
    assert len(rows)==173
    # Validate the reduction to one deletion per context by checking all
    # repeated appearances against their first raw vote vector.
    by={}
    for row in (K/'votes.txt').read_text().splitlines():
        v=tuple(map(int,row.split()));key=v[:5]
        assert by.setdefault(key,v[5:])==v[5:]
    assert len(by)==86
    trials=0
    for op,i,n,a,b,*_ in rows:
        if op!=1:continue
        x=list(by.values())[i-1]
        for w,y in [(x[:20],a),(x[20:],b)]:
            assert y==sum(u!=v for u,v in product(w,w))//2
        trials+=n
    assert trials==126
    js='const radio='+json.dumps(rows,separators=(',',':'))+';\n'
    target=K/'data.js'
    if '--record' in sys.argv and not target.exists():
        with target.open('x',encoding='utf8',newline='\n')as f:f.write(js)
    assert target.read_bytes()==js.encode()
    print('PASS 126 positions reduce to 86 stable contexts. One-third weight reverses after removing all of context 21.')
card=dict(run='Gen 1 · 006 · Lose one vote?',date='27 Dec 2026',
 question='When does a lower pair-disagreement score survive any one missing position or context?',
 scope='The two final-pass cohorts, 20 writers each, 126 positions, 86 exact five-token contexts. Every single deletion type.',
 python='Read the 86 groups in both proof files. Subtract within-bin squares from 400 and halve. Remove the exact contribution from the two weight coefficients.',
 rust='Read the 126 vote vectors. Compare every unordered pair. Delete the first position or its whole context, then recount first and repeated contributions.',
 shared='Same retained final snapshots, context equality, cohort roles, order of first appearance and omission convention. Recorded observations are held fixed.',
 finding='Across all 173 rows, both readers agree on every count.',
 breakdown='Largest tie after one position 181/684. Largest tie after a whole context 25/49. At weight 1/3 the two requests differ.',
 limits='Conditional on the recorded votes. Deleting a scored result does not model retraining or changing future contexts. Agreement alone does not measure accuracy.',
 receipt='python3 -B check.py · votes.txt · CARD.md')
if __name__=='__main__':run(__file__,card,build,control,2)
