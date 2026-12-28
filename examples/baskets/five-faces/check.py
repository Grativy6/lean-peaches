"""Check raw projections, flips, reassignment, symmetry controls and completion."""
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from collections import Counter
from itertools import product,combinations,permutations
from verify import ROOT, require


def build(d, level):
    p = d / ('queries'+str(level))
    subprocess.run(['rustc','--edition=2021','-Dwarnings','-C','overflow-checks=true',
                    '-C','opt-level='+str(level),str(ROOT/'queries.rs'),'-o',str(p)],
                   check=True,timeout=60)
    return p

def agree(progs,lines):
    payload=('\n'.join(lines)+'\n').encode()
    results=[]
    for p in progs:
        run=subprocess.run([p],input=payload,capture_output=True,check=True,timeout=60)
        require(not run.stderr,run.stderr[:400])
        results.append(run.stdout.decode('ascii').splitlines())
    require(len(results[0])==len(lines) and results[0]==results[1],'Rust divergence')
    return results[0]

PAIR=[''.join(p) for p in combinations('1234567',2)]
TRIPLE=[''.join(p) for p in combinations('1234567',3)]
ACTUAL=[''.join(s) for s in product('01',repeat=7)
        if sum((7-i)*(1+int(x)) for i,x in enumerate(s))==42]
def toggle(s):return ''.join(str(1-int(x)) for x in s)
def output(rows,key):
    switch=Counter(''.join(r[-int(i)] for i in key) for r in rows)
    return ''.join(str(switch[format(i,'0'+str(len(key))+'b')]) for i in range(1<<len(key)))

def direct(records):
    import itertools
    rows=sorted(records)
    require(len(set(rows))==8 and all(len(s)==7 for s in rows),'table')
    pairs={key:output(rows,key) for key in PAIR}
    tags={key:output(rows,key) for key in TRIPLE}
    anti=all(toggle(x) in rows for x in rows)
    free=all('0' not in x for x in pairs.values())
    edges=[k for k,x in pairs.items() if x=='2222']
    faces=[k for k,x in tags.items() if x=='11111111']
    graph=(','.join(edges) or '-')+' '+(','.join(faces) or '-')
    if not anti or not free:return f'outside {int(anti)} {int(free)} {graph}'
    require(len(edges)==9 and len(faces)==5,'sizes')
    small=''.join(str(j) for j in range(1,8) if sum(str(j) in k for k in edges)==2)
    require(len(small)==3,'triangle')
    for key,x in tags.items():
        good=all(''.join(p) in edges for p in combinations(key,2))
        require(x.count('0')==(0 if good else 2),'face')
    extra=''.join(str(sum(int(s[-int(i)]) for i in small)%2) for s in rows)
    # Look for every complementary yes/no completion from scratch.
    def dist(u,v):return sum(i!=j for i,j in zip(u,v))
    combos=list(combinations(range(8),2))
    old=[dist(rows[i],rows[j]) for i,j in combos]
    require(Counter(old)=={3:12,4:12,7:4},'before')
    target=[8 if i+j==7 else 4 for i,j in combos]
    candidates=[]
    for x in itertools.product('01',repeat=4):
        s=''.join(x)+toggle(x[::-1])
        if all(n+(s[i]!=s[j])==t for (i,j),n,t in zip(combos,old,target)):candidates.append(s)
    require(set(candidates)=={extra,toggle(extra)},'extra')
    cols=[int(''.join(z),2) for z in zip(*rows[:4])]
    hole=min(int(c[:4],2) for c in candidates)
    return f'fits {",".join(map(str,cols))} {hole} {small} {extra} {graph} 12,12,4 24,4'

def make(keys):
    head=[''.join(str((x>>i)&1) for x in keys) for i in (3,2,1,0)]
    return head+[toggle(x) for x in reversed(head)]

def controls():
    one=ACTUAL[:];one[0]=one[0][:-1]+'1'
    return {'bill':ACTUAL,'flip':[toggle(s[:1])+s[1:] for s in ACTUAL],
            'shuffle':ACTUAL[3:]+ACTUAL[:3],'reverse':[s[::-1] for s in ACTUAL],
            'missing-zero':make(range(1,8)),'missing-seven':make(range(7)),
            'change':one,'repeat-column':[s[:-1]+s[-2] for s in ACTUAL]}

def test(progs):
    tests=[]
    for k,table in controls().items():
        r=','.join(table)
        tests.append(('audit '+r,direct(table)))
        if k in ('bill','change','repeat-column'):print(k,direct(table))
        for p in permutations('1234567',3):
            key=''.join(p)
            tests.append(('read '+r+' '+key,output(table,key)))
    for l in range(8):
        for j in range(7):
            rows=ACTUAL[:];s=rows[l]
            rows[l]=s[:j]+toggle(s[j])+s[j+1:]
            tests.append(('audit '+','.join(rows),direct(rows)))
    for h in range(8):
        for flips in product([False,True],repeat=7):
            cols=[15-i if p else i for i,p in zip([j for j in range(8) if j!=h],flips)]
            rows=make(cols)
            tests.append(('audit '+','.join(rows),direct(rows)))
    for p in permutations(range(7)):
        rows=[''.join(s[i] for i in p) for s in ACTUAL]
        tests.append(('audit '+','.join(rows),direct(rows)))
    answers=agree(progs,[q for q,a in tests])
    for (line,expect),act in zip(tests,answers):require(expect==act,(line,expect,act))
    print('PASS',len(answers),'responses, all orderings of each triple on eight controls, 56 single changes,',
          '8 x 128 omitted key and label conventions, 5040 question permutations')
    print('Single changes with all four pairs of replies still possible',
          sum(x.startswith('outside 0 1') for x in answers[1688:1688+56]))
    r=','.join(ACTUAL)
    bad={'syntax':['','read','audit '+r+' ','audit '+r.replace('1','x',1),'audit '+r.replace('0','０',1),
                   'audit '+r+'\x00','AUDIT '+r,'x'*257],
         'shape':['audit 0','audit '+r+',0000000','audit '+','.join(ACTUAL[:-1])],
         'query':['read '+r+' '+p for p in ['112','901','1234','x23','120','182','12']],
         'repeated':['audit '+','.join(ACTUAL[:7]+ACTUAL[:1])]}
    for why,items in bad.items():
        for q,ans in zip(items,agree(progs,items)):require(why==ans,(q,why,ans))
    for p in progs:
        raw=('read '+r+' 124\r\nread '+r+' 356').encode('ascii')
        require(subprocess.check_output([p],input=b'audit \xff\n'+raw,timeout=5)
                ==b'syntax\n11111111\n11111111\n','framing')
    print('PASS',sum(map(len,bad.values())),'invalid requests and stream framing')

if __name__=='__main__':
    with TemporaryDirectory() as tmp:test([build(Path(tmp),k) for k in (0,3)])
