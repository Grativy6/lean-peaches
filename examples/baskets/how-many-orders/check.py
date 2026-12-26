"""Test position labels against literal removal histories, counting orders by omitted sequence."""
from itertools import combinations,permutations,product
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory
from hashlib import sha256
import subprocess


def check(ok,msg):
    if not ok:raise ValueError(msg)

def build(d,opt,srcname='orders'):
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
def query(t,k,rows,drops,mode='count',arg=''):
    return ' '.join([mode,str(t),str(k),names(drops)]+([str(arg)] if arg!='' else [])+list(rows))

def evaluate(tests,m,drops):
    # Rebuild an actual candidate list after each successive omission.
    live=set(range(m));final=live-set(drops)
    losses=[sum(1<<x for x in a) for a,owners in tests.items() if not owners&final]
    if losses:return 'lost '+str(min(losses)),[]
    known={}
    for q in range(len(drops)+1):
        if q: live.remove(drops[q-1])
        for i in final-known.keys():
            only=[(len(a),sum(1<<x for x in a)) for a,h in tests.items() if h&live=={i}]
            if only:known[i]=(q,min(only)[1])
    if len(known)!=len(final):return 'extra '+str(min(final-known.keys())+1),[]
    waits=sorted([(i,h,a) for i,(h,a) in known.items()],key=lambda r:(-r[1],r[0]))
    total=1
    for j,(_,h,_) in enumerate(waits):total*=len(drops)+j+1-h
    return ' '.join(['ok',str(total)]+[f'{i+1}:{h}:{a}' for i,h,a in waits]),waits

def indexed(drops,waits,rank):
    # Consume the higher-order digits first and insert survivors in threshold order.
    n=1
    for j,(_,h,_) in enumerate(waits):n*=len(drops)+j+1-h
    check(0<=rank<n,'range')
    w=list(drops)
    for i,h,_ in waits:
        n//=len(w)+1-h
        offset,rank=divmod(rank,n)
        w.insert(h+offset,i)
    return tuple(w)

def trial(t,k,rows,old,checks,stats):
    m=len(rows)
    tests=active(t,k,rows)
    actual=defaultdict(set)
    hist=Counter()
    for w in permutations(range(m)):
        remain=greedy(tests,w)
        actual[tuple(i for i in w if i not in remain)].add(w)
        hist[sum(1<<i for i in remain)]+=1
    old.append((encode(t,k,rows),'orders '+' '.join(f'{s}:{hist[s]}' for s in sorted(hist))))
    stats['tables']+=1
    different=defaultdict(set)
    for d in range(m+1):
        for drops in permutations(range(m),d):
            response,waits=evaluate(tests,m,drops)
            stats[response.split()[0]]+=1
            checks.append((query(t,k,rows,drops),response))
            check(response.startswith('ok ')==(drops in actual),'reachable')
            if not response.startswith('ok '):continue
            total=int(response.split()[1])
            different[frozenset(drops)].add(total)
            check(total==len(actual[drops]),'count')
            seen=set()
            for z in range(total):
                w=indexed(drops,waits,z)
                checks.append((query(t,k,rows,drops,'pick',z),names(w)))
                checks.append((query(t,k,rows,drops,'locate',names(w)),str(z)))
                seen.add(w)
                stats['orders']+=1
            check(seen==actual[drops],'bijection')
            checks.append((query(t,k,rows,drops,'pick',total),'outside'))
            # All other permutations must be rejected for this branch.
            for w in permutations(range(m)):
                if w not in seen:
                    checks.append((query(t,k,rows,drops,'locate',names(w)),'outside'))
                    stats['outside']+=1
    stats['unequal branches']+=sum(len(a)>1 for a in different.values())

def test(progs,requests):
    for exe in progs:
        results=call(exe,[q for q,_ in requests])
        for (q,expected),actual in zip(requests,results,strict=True):check(expected==actual,(q,expected,actual))

def sweep(tools,prior):
    stats=Counter()
    for t,max_m in enumerate([5,5,4,3]):
        for m in range(max_m+1):
            for k in range(t+2):
                old=[];checks=[]
                for words in product([bitword(t,x) for x in range(1<<t)],repeat=m):
                    trial(t,k,words,old,checks,stats)
                    if len(checks)>=8000:test(tools,checks);checks=[]
                test(prior,old)
                if checks:test(tools,checks)
    print('PASS smaller grid',dict(sorted(stats.items())),flush=True)
    old=[];checks=[];more=Counter()
    trial(4,1,['0111','1011','1100','0011','0110'],old,checks,more)
    test(tools,checks);test(prior,old)
    print('PASS cover exercise',dict(sorted(more.items())),old[0])

def stress(tools):
    masks=[(1<<a)|(1<<b) for a,b in combinations(range(9),2)][:34]
    rows=[bitword(9,511^x) for x in masks]
    total=factorial(34)
    msg=' '.join(['ok',str(total)]+[f'{i+1}:0:{x}' for i,x in enumerate(masks)])
    cases=[(query(9,2,rows,()),msg)]
    for z in [0,1,2**64,10**35,total-1]:
        w=indexed([],[(i,0,x) for i,x in enumerate(masks)],z)
        cases.append((query(9,2,rows,(),'pick',z),names(w)))
        cases.append((query(9,2,rows,(),'locate',names(w)),str(z)))
    cases.append((query(9,2,rows,(),'pick',total),'outside'))
    repeated=['0'*17]*34
    cases.append((query(17,17,repeated,tuple(range(33))),'ok 1 34:33:0'))
    cases.append((query(17,17,repeated,tuple(range(34))),'lost 0'))
    test(tools,cases)
    print('PASS',len(cases),'large cases, including the last of',total,'schedules.')
    bad=['','count','count 18 1 -','count 2 18 -','count 2 1 2 10','count 2 1 1,1 10',
         'count 2 1 0 10','count 0 1 - 0','count 1 0 - '+'0 '*35,'count 02 1 -',
         'pick 1 1 - 01 0','locate 2 1 - 1,1 01 10','locate 2 1 - 1 01 10','locate 2 1 - 1,3 01 10',
         'pick 0 0 - '+str(2**128),'count 2 1 - １0','count 2 1 - 0','rate 2 1 - 11']
    test(tools,[(q,'invalid') for q in bad])
    print('PASS',len(bad),'format rejections per build.')

if __name__=='__main__':
    with TemporaryDirectory() as td:
        d=Path(td)
        check(sha256((Path(__file__).resolve().parent/'rust/orders.rs').read_bytes()).hexdigest()==
            '37b6fd2aa984e834eefd9e83c3df5afcf26f9d17d55b646ddf872918e255b672','old reader')
        tools=[build(d,k,'route') for k in (0,3)]
        prior=[build(d,k) for k in (0,3)]
        stress(tools)
        sweep(tools,prior)
