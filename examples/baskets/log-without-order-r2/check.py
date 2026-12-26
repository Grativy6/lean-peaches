"""Check the omission-subset recurrence against full executions and individual logs."""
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

def expected(tests,m,target,orders):
    held=set(ids(m,target))
    lost=[sum(1<<x for x in a) for a,yes in tests.items() if not yes&held]
    if lost:
        check(not orders,'missing');return 'lost '+str(min(lost))
    extra=free(tests,held)
    if extra:
        check(not orders,'redundant');return 'extra '+str(min(extra)+1)
    check(orders,'nonempty endpoint')
    first=Counter(w[0] for w in orders if w)
    protected=((1<<m)-1)^sum(1<<i for i in free(tests,set(range(m))))
    return f'ok {len(orders)} {1<<(m-len(held))} {protected} | '+','.join(str(first[i]) for i in range(m))

def trial(t,k,rows,batches,stats):
    m=len(rows);tests=active(t,k,rows)
    groups=schedules(tests,m)
    stats['tables']+=1
    new,prior,logs=batches
    prior.append((encode(t,k,rows),'orders '+' '.join(f'{v}:{len(groups[v])}' for v in sorted(groups))))
    for target in range(1<<m):
        keep=ids(m,target)
        orders=groups.get(target,[])
        response=expected(tests,m,target,orders)
        stats[response.split()[0]]+=1
        new.append((query(t,k,rows,keep),response))
        if not orders:continue
        total=0
        for omit in permutations(ids(m,((1<<m)-1)^target)):
            msg=direct(tests,m,omit)[0]
            total+=int(msg.split()[1]);logs.append((query(t,k,rows,omit),msg))
            stats['fixed logs']+=1
        check(total==len(orders),'sum over logs')
        where={v:i for i,v in enumerate(orders)}
        for z,w in enumerate(orders):
            new.append((query(t,k,rows,keep,'pick',z),names(w)))
        new.append((query(t,k,rows,keep,'pick',len(orders)),'outside'))
        for w in permutations(range(m)):
            new.append((query(t,k,rows,keep,'locate',names(w)),str(where.get(w,'outside'))))
            stats['inside' if w in where else 'outside']+=1

def sweep(readers):
    def verify(sets):
        for exes,qs in zip(readers,sets,strict=True):
            if qs:test(exes,qs)
    stats=Counter()
    for t,max_m in enumerate([5,5,4,3]):
        for m in range(max_m+1):
            for k in range(t+2):
                sets=[[],[],[]]
                for rows in product([bitword(t,x) for x in range(1<<t)],repeat=m):
                    trial(t,k,rows,sets,stats)
                    if len(sets[0])>12000:verify(sets);sets=[[],[],[]]
                verify(sets)
    print('PASS smaller grid',dict(sorted(stats.items())))
    more=Counter();sets=[[],[],[]]
    trial(4,1,['0111','1011','1100','0011','0110'],sets,more)
    verify(sets)
    print('PASS buyer case',dict(sorted(more.items())))
    for q,a in sets[0]:
        if q.startswith('count 4 1 1,2,3 '):print(q,'=>',a)

def stress(tools):
    # 34! fits in u128 but multiplying by the number of interchangeable
    # omissions first would overflow. Every order here reaches the same target.
    n=14;m=34
    rows=[bitword(n,(1<<n)-1-(1<<i)) for i in range(n)]+['1'*n]*(m-n)
    keep=tuple(range(n));total=factorial(m);maximum=(1<<128)-1
    check(total<maximum<(m-n)*total,'must exercise excess intermediate')
    reply=f'ok {total} {1<<(m-n)} {(1<<n)-1} | '+','.join([str(factorial(m-1))]*m)
    reverse=names(reversed(range(m)))
    big=[(query(n,1,rows,keep),reply),(query(n,1,rows,keep,'pick',total-1),reverse),
         (query(n,1,rows,keep,'locate',reverse),str(total-1)),
         (query(n,1,rows,keep,'pick',total),'outside')]
    test(tools,big)
    print('PASS all orders reachable with',m,'rows and',2**(m-n),'states. Total',total)
    print('Unsafe product',(m-n)*total,'greater than',maximum)
    cases=[('count 0 0 - -','lost 0'),('count 0 0 -','ok 1 1 0 | '),
           ('count 0 0 1,2 - -','extra 1'),('count 1 1 - '+'0 '*21,'limit'),
           ('count 17 17 1 '+'0'*17,'ok 1 1 1 | 1')]
    test(tools,cases)
    bad=['','count','count 18 1 -','count 2 18 -','count 2 1 2 10','count 2 1 1,1 10',
         'count 2 1 0 10','count 0 1 - 0','count 1 0 - '+'0 '*35,'count 02 1 -',
         'pick 1 1 - 01 0','locate 2 1 - 1,1 01 10','locate 2 1 - 1 01 10','locate 2 1 - 1,3 01 10',
         'pick 0 0 - '+str(2**128),'count 2 1 - １0','count 2 1 - 0','rate 2 1 - 11']
    test(tools,[(q,'invalid') for q in bad])
    print('PASS',len(big),'large cases,',len(cases),'edge cases and',len(bad),'bad inputs per build.')

if __name__=='__main__':
    with TemporaryDirectory() as td:
        d=Path(td)
        for name,want in [('orders','37b6fd2aa984e834eefd9e83c3df5afcf26f9d17d55b646ddf872918e255b672'),
                          ('choices','c497832d5bddf38c3e61807533cc357f064f53bb605124b59277db59af943ab9')]:
            check(sha256((Path(__file__).resolve().parent/'rust'/(name+'.rs')).read_bytes()).hexdigest()==want,name)
        readers=[[build(d,k,src) for k in (0,3)] for src in ['summary','orders','choices']]
        stress(readers[0])
        sweep(readers)
