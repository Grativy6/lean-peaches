"""Compare release products and direct one-row removals with actual greedy permutations."""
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


from math import prod

def series(v):return ','.join(map(str,v)) or '-'
def alternative(d,p):return d[:p]+(d[p+1],d[p])+d[p+2:]

def free(tests,live):
    return {i for i in live if all((live-{i})&yes for yes in tests.values())}

def direct(tests,m,drops):
    old,waits=evaluate(tests,m,drops)
    if not old.startswith('ok'):return old,old,[],[],[]
    masks=[];rates=[]
    live=set(range(m))
    for i in drops:
        can=free(tests,live)
        check(i in can,'attempt blocked')
        masks.append(sum(1<<x for x in can))
        rates.append(len(can))
        live.remove(i)
    widths=[len(drops)+j+1-h for j,(_,h,_) in enumerate(waits)]
    check(sorted(widths+rates)==list(range(1,m+1)),'partition')
    num=int(old.split()[1])
    check(num*prod(rates)==factorial(m),'product')
    return ' '.join(['ok',str(num),series(rates),series(widths),series(masks)]),old,waits,rates,masks

def compare(s,h,p):
    first,_,_,x,_=s
    second,_,_,y,masks=h
    if not x:return first
    a,b=int(first.split()[1]),int(second.split()[1])
    check(a*x[p+1]==b*y[p+1] and all(x[q]==y[q] for q in range(len(x)) if q!=p+1),'one checkpoint')
    return first+f' | {x[p+1]} {y[p+1]} {masks[p+1]} {b}'

def trial(t,k,rows,sets,stats):
    m=len(rows);tests=active(t,k,rows)
    freq=Counter()
    for w in permutations(range(m)):
        live=greedy(tests,w)
        freq[tuple(i for i in w if i not in live)]+=1
    targets=Counter()
    for d in freq:targets[sum(1<<i for i in set(range(m))-set(d))]+=freq[d]
    sets[2].append((encode(t,k,rows),'orders '+' '.join(f'{s}:{targets[s]}' for s in sorted(targets))))
    stats['tables']+=1;stats['schedules']+=sum(freq.values())
    for size in range(m+1):
        plans={d:direct(tests,m,d) for d in permutations(range(m),size)}
        for drops,s in plans.items():
            output=s[0]
            stats[output.split()[0]]+=1
            req=query(t,k,rows,drops)
            sets[0].append((req,output));sets[1].append((req,s[1]))
            check((freq[drops]>0)==output.startswith('ok '),'reachability')
            if not output.startswith('ok '):continue
            check(freq[drops]==int(output.split()[1]),'exact count')
            for p in range(size-1):
                other=alternative(drops,p)
                new=plans[other]
                sets[0].append((query(t,k,rows,drops,'swap',p+1),compare(s,new,p)))
                if drops[p]>drops[p+1]:continue
                a,b=freq[drops],freq[other]
                check(max(a,b)<=(1+m-size)*min(a,b),'ratio')
                stats['adjacent pairs']+=1
                if a!=b:stats['changed']+=1
                if max(a,b)==(1+m-size)*min(a,b):stats['sharp']+=1

def test(progs,requests):
    for exe in progs:
        results=call(exe,[q for q,_ in requests])
        for (q,expected),actual in zip(requests,results,strict=True):check(expected==actual,(q,expected,actual))

def sweep(readers):
    stats=Counter()
    def verify(sets):
        for tools,items in zip(readers,sets,strict=True):test(tools,items)
    for t,max_m in enumerate([5,5,4,3]):
        for m in range(max_m+1):
            for k in range(t+2):
                sets=[[],[],[]]
                for rows in product([bitword(t,x) for x in range(1<<t)],repeat=m):
                    trial(t,k,rows,sets,stats)
                    if len(sets[0])>8000:verify(sets);sets=[[],[],[]]
                if sets[0]:verify(sets)
    print('PASS original grid',dict(sorted(stats.items())),flush=True)
    extra=Counter();sets=[[],[],[]]
    trial(4,1,['0111','1011','1100','0011','0110'],sets,extra)
    verify(sets);print('PASS five-quote case',dict(sorted(extra.items())))
    for q,a in sets[0]:
        if q.startswith(('swap 4 1 4,5 ','swap 4 1 5,4 ')):print(q,'=>',a)

def stress(readers):
    cases=[]
    for n in range(1,18):
        rows=['0'*n,'1'*n]+[bitword(n,((1<<n)-1)^(1<<i)) for i in range(n)]
        tests=active(n,1,rows)
        a=direct(tests,n+2,(0,1));b=direct(tests,n+2,(1,0))
        check(int(a[0].split()[1])==factorial(n+1) and int(b[0].split()[1])==factorial(n),'attainment')
        cases.append((query(n,1,rows,(0,1),'swap',1),compare(a,b,0)))
        cases.append((query(n,1,rows,(1,0),'swap',1),compare(b,a,0)))
    print('At 17 survivors',cases[-2][1])
    masks=[(1<<a)|(1<<b) for a,b in combinations(range(9),2)][:34]
    rows=[bitword(9,511^x) for x in masks]
    cases.append((query(9,2,rows,()),f'ok {factorial(34)} - '+series(range(1,35))+' -'))
    repeated=['0'*17]*34
    drops=tuple(range(33))
    ways=series(range(34,1,-1))
    members=series((1<<34)-(1<<i) for i in range(33))
    cases.append((query(17,17,repeated,drops),f'ok 1 {ways} 1 {members}'))
    cases.append((query(17,17,repeated,tuple(range(34))),'lost 0'))
    test(readers[0],cases)
    bad=['','count','count 18 1 -','count 2 18 -','count 2 1 2 10','count 2 1 1,1 10',
         'count 2 1 0 10','count 0 1 - 0','count 1 0 - '+'0 '*35,'count 02 1 -',
         'swap 1 1 - 1 0','swap 2 1 1,2 0 01 10','swap 2 1 1,2 2 01 10','swap 2 1 1,2 01 01 10',
         'swap 0 0 - '+str(2**128),'count 2 1 - １0','count 2 1 - 0','rate 2 1 - 11']
    test(readers[0],[(q,'invalid') for q in bad])
    print('PASS',len(cases),'sharp and large tests,',len(bad),'invalid inputs per build.')

if __name__=='__main__':
    with TemporaryDirectory() as td:
        d=Path(td)
        for name,want in [('orders','37b6fd2aa984e834eefd9e83c3df5afcf26f9d17d55b646ddf872918e255b672'),
                          ('route','dbcbbf2d4c99c051f6451a9d0be6827c24f6b65873bdc127dd8352c6427272ae')]:
            check(sha256((Path(__file__).resolve().parent/'rust'/(name+'.rs')).read_bytes()).hexdigest()==want,name)
        readers=[[build(d,k,src) for k in (0,3)] for src in ['choices','route','orders']]
        stress(readers)
        sweep(readers)
