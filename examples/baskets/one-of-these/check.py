"""Derive minimal groups from all successful schedules and compare a direct rival reader."""
from itertools import combinations,permutations,product
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory
from hashlib import sha256
import subprocess


def check(ok,msg):
    if not ok:raise ValueError(msg)

def build(d,opt,srcname='groups'):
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
def query(t,k,rows,drops,mode='groups',arg=''):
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

def variants(m,kept):
    missing=tuple(i for i in range(m) if i not in kept)
    for n in range(len(missing)+1):
        yield from combinations(missing,n)

def minimal_groups(tests,m,kept,orders):
    status,need,reasons=facts(tests,m,kept,orders)
    if not orders:return status,[]
    primes=[]
    for i in sorted(kept):
        required=[]
        for v in variants(m,kept):
            holds=all(any(w.index(j)<w.index(i) for j in v) for w in orders)
            check(holds==all(bits(v)&b for b in reasons[i]),'hit tests')
            if holds and not any(set(r)<=set(v) for r in required):
                required.append(v);primes.append((i,v))
        check({r[0] for r in required if len(r)==1}==need[i],'pair projection')
    width=max([len(r) for _,r in primes]+[0])
    check((width<=1)==status.startswith('exact'),'depth 1')
    return 'ok '+str(width)+' |'+''.join(f' {i+1}:{names(v)}' for i,v in primes),primes

def passes(w,i,group):
    return any(w.index(j)<w.index(i) for j in group)

def examine(tests,m,kept,i,g,orders,needed):
    members=set(g)
    seq=probe(m,kept,i,set(range(m))-members)
    active=[v for j,v in needed if j==i and set(v)<=members]
    if not active:
        check(seq in orders and not passes(seq,i,g),'reversal')
        return 'optional '+names(seq)
    if g not in active:
        for j in sorted(members,reverse=True):
            if any(j not in v for v in active):
                members.remove(j)
                active=[v for v in active if j not in v]
        check(len(active)==1,'minimal remainder')
        return 'redundant '+names(active[0])
    check(seq not in orders,'critical failure')
    for j,branch in needed:
        check(passes(seq,j,branch)==((i,g)!=(j,branch)),'exactly one rule')
    marks=[]
    for j in g:
        pool=[(len(a),bits(a)) for a,owners in tests.items() if owners&kept=={i} and owners&members=={j}]
        check(pool,'private test')
        marks.append(f'{j+1}:{min(pool)[1]}')
    return f'essential {names(seq)} | '+' '.join(marks)

def trial(t,k,words,checks,old,hist):
    m=len(words)
    tests=active(t,k,words)
    actual=schedules(tests,m)
    hist['tables']+=1
    hist['orders']+=sum(map(len,actual.values()))
    for mask in range(1<<m):
        kept=set(ids(m,mask));orders=set(actual.get(mask,[]))
        msg,groups=minimal_groups(tests,m,kept,orders)
        pairs,_,_=facts(tests,m,kept,orders)
        checks.append((query(t,k,words,sorted(kept)),msg))
        old.append((query(t,k,words,sorted(kept),'pairs'),pairs))
        hist[msg.split()[0]]+=1
        if not orders:continue
        width=int(msg.split()[1])
        check(width<=comb(t,min(k,t)),'card bound')
        hist['width '+str(width)]+=1
        for w in permutations(range(m)):
            hit=[len(q) for i,q in groups if not passes(w,i,q)]
            check((not hit)==(w in orders),'full checklist')
            if hit and min(hit)>1:hist['missed by pairs']+=1
        for i in sorted(kept):
            for g in variants(m,kept):
                arg=f'{i+1} '+names(g)
                result=examine(tests,m,kept,i,g,orders,groups)
                hist[result.split()[0]]+=1
                checks.append((query(t,k,words,sorted(kept),'inspect',arg),result))

def sweep(tools,prior):
    stats=Counter()
    for t,max_m in enumerate([5,5,4,3]):
        for m in range(max_m+1):
            for k in range(t+2):
                checks=[];old=[]
                for words in product([bitword(t,x) for x in range(1<<t)],repeat=m):
                    trial(t,k,words,checks,old,stats)
                test(tools,checks);test(prior,old)
    print('PASS smaller tables',dict(sorted(stats.items())))
    controls=Counter();checks=[];old=[]
    for k in (1,2):trial(4,k,['0111','1011','1100','0011','0110'],checks,old,controls)
    test(tools,checks);test(prior,old)
    print('PASS five-quote exercise',dict(sorted(controls.items())))
    for q,a in checks:
        if q.startswith(('groups 4 1 3,4 ','inspect 4 1 3,4 4 ')):print(q,'=>',a)

def gallery(t,k):
    sets=sorted(sum(1<<i for i in x) for x in combinations(range(t),min(t,k)))
    return [bitword(t,0)]+[bitword(t,((1<<t)-1)^x) for x in sets],sets

def stress(tools):
    cases=[]
    for t in range(18):
        for k in range(t+1):
            if comb(t,k)>319:continue
            words,subs=gallery(t,k)
            rivals=tuple(range(1,len(words)))
            cases.append((query(t,k,words,[0]),f'ok {len(subs)} | 1:{names(rivals)}'))
            expected='essential '+names(range(len(words)))+' | '+' '.join(f'{j+2}:{0 if k==t else v}' for j,v in enumerate(subs))
            cases.append((query(t,k,words,[0],'inspect','1 '+names(rivals)),expected))
    test(tools,cases)
    print('PASS',len(cases)//2,'attaining tables and their entire private-test vectors.')
    words,sets=gallery(17,2)
    checks=[]
    for j in range(1,137):
        reduced=[x for x in range(1,137) if x!=j]
        checks.append((query(17,2,words,[0],'inspect','1 '+names(reduced)),
            'optional '+names([j,0]+reduced)))
    test(tools,checks)
    print('PASS 17 items, 137 quotes, 136 members. All 136 one-member deletions produce an explicit reverse schedule.')
    # Every specialist duplicated. Direct inspection is still possible although
    # the full collection of minimal groups is beyond the small-list mode.
    doubled=words+words[1:]
    test(tools,[(query(17,2,doubled,[0]),'limit'),
        (query(17,2,doubled,[0],'inspect','1 -'),'optional '+names(list(range(1,len(doubled)))+[0]))])
    bad=['','groups','groups 18 1 -','groups 2 18 -','groups 2 1 2 10','groups 2 1 1,1 10',
         'groups 2 1 0 10','groups 0 1 - 0','groups 1 0 - '+'0 '*321,'groups 02 1 -',
         'inspect 1 1 1 1 1 0','inspect 2 1 1 2 - 01 10','inspect 2 1 1 1 2,2 01 10',
         'inspect 2 1 1 1 0 01','inspect 0 0 - 0 -','groups 2 1 - １0','groups 2 1 - 0','rate 2 1 - 11']
    test(tools,[(q,'invalid') for q in bad])
    print('PASS explicit list limit, individual check on the same input and',len(bad),'invalid requests per build.')

if __name__=='__main__':
    with TemporaryDirectory() as td:
        d=Path(td)
        check(sha256((Path(__file__).resolve().parent/'rust/pairs.rs').read_bytes()).hexdigest()==
            '2d6647b0fef2ea5e9c4c3a4983a31c531585de60010ffb246b58fc928153907b','prior reader')
        tools=[build(d,k) for k in (0,3)]
        prior=[build(d,k,'pairs') for k in (0,3)]
        stress(tools)
        sweep(tools,prior)
