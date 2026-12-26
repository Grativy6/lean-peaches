"""Compare compulsory precedences to every legal order and every admissible test."""
from itertools import combinations,permutations,product
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory
from hashlib import sha256
import subprocess


def check(ok,msg):
    if not ok:raise ValueError(msg)

def build(d,opt,srcname='pairs'):
    src=Path(__file__).resolve().parent/'rust'/(srcname+'.rs')
    exe=d/f'{srcname}{opt}'
    subprocess.run(['rustc','-Dwarnings','--edition=2021','-C',f'opt-level={opt}',src,
                    '-o',exe],check=True,timeout=45)
    print(src.name,sha256(src.read_bytes()).hexdigest(),'opt',opt,flush=True)
    return exe

def call(exe,lines):
    p=subprocess.run([exe],text=True,capture_output=True,input='\n'.join(lines)+'\n',
                     check=True,timeout=40)
    replies=p.stdout.splitlines()
    check(not p.stderr and len(replies)==len(lines),'reader protocol')
    return replies

from math import comb,factorial

def encode(t,k,words,order=None):
    fields=['all' if order is None else 'run',str(t),str(k)]
    if order is not None:fields.append(','.join(str(j+1) for j in order) or '-')
    return ' '.join(fields+list(words))

def bitword(t,mask):
    return ''.join(str(mask>>j&1) for j in range(t)) or '-'

def active(t,k,words):
    # Build the original truth table without group projections.
    tests={}
    for size in range(min(k,t)+1):
        for a in combinations(range(t),size):
            match={i for i,w in enumerate(words) if all(w[j]=='0' for j in a)}
            if match:tests[a]=match
    return tests

def greedy(tests,order):
    live=set(order)
    for i in order:
        if all((live-{i})&positive for positive in tests.values()):live.remove(i)
    return live

from collections import defaultdict

def names(order):return ','.join(str(i+1) for i in order) or '-'
def query(t,k,rows,drops,mode='pairs',arg=''):
    return ' '.join([mode,str(t),str(k),names(drops)]+([str(arg)] if arg!='' else [])+list(rows))

def test(progs,requests):
    for exe in progs:
        results=call(exe,[q for q,_ in requests])
        for (q,expected),actual in zip(requests,results,strict=True):check(expected==actual,(q,expected,actual))


def schedules(tests,m):
    all_orders=defaultdict(list)
    for w in permutations(range(m)):
        live=greedy(tests,w)
        all_orders[sum(1<<i for i in live)].append(w)
    return all_orders

def ids(m,value):return tuple(i for i in range(m) if value>>i&1)


def bits(w):return sum(1<<i for i in w)

def probe(m,kept,i,before):
    return tuple(sorted(range(m),key=lambda j:1 if j==i else 3 if j in kept else 0 if j in before else 2))

def alternatives(tests,kept,i):
    best={}
    for a,h in tests.items():
        if h&kept!={i}:continue
        key=bits(h-{i})
        best[key]=min(best.get(key,(100,0)),(len(a),bits(a)))
    return {u:best[u][1] for u in sorted(best,key=lambda r:(r.bit_count(),r))
            if not any(v!=u and (v&u)==v for v in best)}

def facts(tests,m,kept,orders):
    lost=[bits(a) for a,hits in tests.items() if not hits&kept]
    if lost:
        check(not orders,'coverage')
        return 'lost '+str(min(lost)),{},{}
    redundant=[i for i in kept if not any(h&kept=={i} for h in tests.values())]
    if redundant:
        check(not orders,'redundancy')
        return 'extra '+str(min(redundant)+1),{},{}
    check(orders,'no schedules')
    # Derive all compulsory pairs straight from the actual successful orders.
    need={i:{j for j in range(m) if all(w.index(j)<w.index(i) for w in orders)} for i in range(m)}
    check(all(not need[i] for i in range(m) if i not in kept),'forced omission')
    choices={i:alternatives(tests,kept,i) for i in sorted(kept)}
    head='exact'
    out=[]
    for i,variants in choices.items():
        common=bits(need[i])
        check(all(b&common==common for b in variants),'missing predecessor')
        check(all(any(not b>>j&1 for b in variants) or j in need[i] for j in range(m)),'extra predecessor')
        if common not in variants and head=='exact':
            head=f'gap {i+1} '+names(probe(m,kept,i,need[i]))
        out.append(f"{i+1}:{common}:{variants.get(common,'-')}")
    return head+' |'+(' '+' '.join(out) if out else ''),need,choices

def assess(kept,need,choices,w):
    past=set()
    first=None
    for i in w:
        if i in kept:
            missing=need[i]-past
            if missing:return f'pair {min(missing)+1} {i+1}'
            if not any(u & ~bits(past)==0 for u in choices[i]) and first is None:first=i
        past.add(i)
    return 'works' if first is None else f'choice {first+1}'

def trial(t,k,words,answers,old,stats):
    m=len(words)
    tests=active(t,k,words)
    groups=schedules(tests,m)
    old.append((encode(t,k,words),'orders '+' '.join(f'{mask}:{len(groups[mask])}' for mask in sorted(groups))))
    stats['tables']+=1
    for mask in range(1<<m):
        keep=set(ids(m,mask));kept=sorted(keep)
        play=set(groups.get(mask,[]))
        report,need,choices=facts(tests,m,keep,play)
        kind=report.split()[0]
        stats[kind]+=1
        answers.append((query(t,k,words,kept),report))
        if not play:continue
        predicted=t<=k or k==0 or m<=k+1
        if predicted:check(kind=='exact','safe region')
        for i,alt in choices.items():
            text='reasons '+' '.join(f'{u}:{price}' for u,price in alt.items())
            answers.append((query(t,k,words,kept,'reasons',i+1),text))
            stats['row families']+=1
        for i in range(m):
            for j in range(m):
                if i==j:continue
                if j in need[i]:
                    what='required';stats['required pairs']+=1
                else:
                    w=probe(m,keep,i,set(range(m))-{j})
                    check(w in play and w.index(i)<w.index(j),'reverse')
                    what='reverse '+names(w);stats['legal reversals']+=1
                answers.append((query(t,k,words,kept,'before',f'{j+1},{i+1}'),what))
        counter=False
        for w in permutations(range(m)):
            status=assess(keep,need,choices,w)
            check((status=='works')==(w in play),'classifier')
            stats[status.split()[0]]+=1
            if status.startswith('choice '):counter=True
            answers.append((query(t,k,words,kept,'order',names(w)),status))
        check((kind=='gap')==counter,'false positive characterization')
        if kind=='gap':
            example=report.split()[2]
            w=tuple(int(x)-1 for x in example.split(','))
            check(assess(keep,need,choices,w).startswith('choice '),'canonical failure')
            if not any(need.values()):stats['silent gap']+=1

def sweep(tools,prior):
    stats=Counter()
    for t,max_m in enumerate([5,5,4,3]):
        for m in range(max_m+1):
            for k in range(t+2):
                checks=[];old=[]
                for words in product([bitword(t,x) for x in range(1<<t)],repeat=m):
                    trial(t,k,words,checks,old,stats)
                    if len(checks)>16000:test(tools,checks);checks=[]
                if checks:test(tools,checks)
                test(prior,old)
    print('PASS complete small grid',dict(sorted(stats.items())))
    controls=Counter();checks=[];old=[]
    for k in [1,2]:
        trial(4,k,['0111','1011','1100','0011','0110'],checks,old,controls)
    test(tools,checks)
    test(prior,old)
    print('PASS buyer sheet at two caps',dict(sorted(controls.items())))
    for query0,v in checks:
        if query0.startswith(('pairs 4 1 3,4 ','order 4 1 3,4 4,1,2,5,3 ','reasons 4 1 3,4 4 ')):print(query0,'=>',v)

def stress(tools):
    cases=[]
    for k in range(1,17):
        t=k+1
        words=['0'*t]+[bitword(t,1<<min(j,k)) for j in range(63)]
        cases.append((query(t,k,words[:k+1],[0]),f'exact | 1:0:{(1<<k)-1}'))
        for n in (k+2,64):
            cases.append((query(t,k,words[:n],[0]),'gap 1 '+names(range(n))+' | 1:0:-'))
            cases.append((query(t,t,words[:n],[0]),f'exact | 1:0:{(1<<t)-1}'))
    # The empty test makes each other row compulsory, even the highest ID.
    cases.append((query(0,0,['-']*64,[0]),f'exact | 1:{(1<<64)-2}:0'))
    test(tools,cases)
    bad=['','pairs','pairs 18 1 -','pairs 2 18 -','pairs 2 1 2 10','pairs 2 1 1,1 10',
         'pairs 2 1 0 10','pairs 0 1 - 0','pairs 1 0 - '+'0 '*65,'pairs 02 1 -',
         'before 1 1 1 1,1 0','order 2 1 - 1,1 01 10','order 2 1 - 1 01 10','order 2 1 - 1,3 01 10',
         'reasons 11 1 1 1 '+'0'*11,'reasons 1 1 - 1 0','reasons 1 1 1 0 0',
         'pairs 2 1 - １0','pairs 2 1 - 0','rate 2 1 - 11']
    test(tools,[(q,'invalid') for q in bad])
    print('PASS',len(cases),'boundary cases and',len(bad),'invalid requests per profile.')

if __name__=='__main__':
    with TemporaryDirectory() as td:
        d=Path(td)
        check(sha256((Path(__file__).resolve().parent/'rust/orders.rs').read_bytes()).hexdigest()==
            '37b6fd2aa984e834eefd9e83c3df5afcf26f9d17d55b646ddf872918e255b672','prior reader')
        tools=[build(d,k) for k in (0,3)]
        prior=[build(d,k,'orders') for k in (0,3)]
        stress(tools)
        sweep(tools,prior)
