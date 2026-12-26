"""Compare two policies with actual quote removals and an explicit prior reader."""
from math import comb,factorial
from itertools import combinations,permutations,product
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory
from hashlib import sha256
import subprocess


def check(ok,msg):
    if not ok:raise ValueError(msg)

def build(d,opt,srcname='compare'):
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

def names(order):return ','.join(str(i+1) for i in order) or '-'
def test(progs,requests):
    for exe in progs:
        results=call(exe,[q for q,_ in requests])
        for (q,expected),actual in zip(requests,results,strict=True):check(expected==actual,(q,expected,actual))



def bits(us):
    return sum(1<<i for i in us)

def labels(m,s):
    return [j+1 for j in range(m) if s>>j&1]

def probe(m,s):
    return labels(m,s)+[0]+labels(m,((1<<m)-1)^s)

def headings(t,k,words):
    # Full-size item masks are sorted numerically, not lexicographically.
    tests=active(t,k,[bitword(t,0),*words])
    heads=sorted((bits(g),bits(i-1 for i in group if i)) for g,group in tests.items() if len(g)==min(k,t))
    return [z for _,z in heads]

def reason(masks,s):
    return next((i for i,v in enumerate(masks,1) if v&s==v),0)

def transition(m,left,right):
    mapping=[]
    for b,s in enumerate(left,1):
        j=reason(right,s)
        if not j:return f'switch {b} {s} '+names(probe(m,s))
        mapping.append(j-1)
    return 'keeps '+names(mapping)

def scope(t,k,x):
    masks=headings(t,k,x)
    tests=active(t,k,[bitword(t,0),*x])
    m=len(x)
    outcomes=[greedy(tests,w)=={0} for w in permutations(range(m+1))]
    return t,k,x,masks,outcomes

def line(a,b):
    t,k,x,_,_=a
    h,l,y,_,_=b
    check(len(x)==len(y),'mismatch in positions')
    return ' '.join([str(t),str(k),str(h),str(l),str(len(x)),*x,*y])

def histogram(rows):
    return tuple(sum(col) for col in zip(*rows,strict=True))

def display(v):
    return ','.join(map(str,v))

def compare(a,b):
    m=len(a[2])
    rows=[[0]*4 for i in range(m+1)]
    for w,x,y in zip(permutations(range(m+1)),a[4],b[4],strict=True):
        rows[w.index(0)][x+2*y]+=1
    costs=histogram(rows)
    arrows=[]
    for s,p,q in [(1,a[3],b[3]),(2,b[3],a[3])]:
        arrow=transition(m,p,q)
        check(arrow.startswith('keeps')==(costs[s]==0),'map versus actual review')
        arrows.append(arrow)
    return ' | '.join([display(costs),' '.join(map(display,rows)),*arrows])

def sample():
    return (scope(4,1,['0111','0101','1001','1010','0100']),
            scope(4,1,['1011','0101','0101','0110','1000']))

def group_list(exe,a):
    t,k,x,_,outcome=a
    m=len(x)
    request=f'groups {t} {k} 1 '+' '.join([bitword(t,0),*x])
    reply=call(exe,[request])[0].split()
    check(reply[0]=='ok' and reply[2]=='|','old reader')
    groups=[]
    for z in reply[3:]:
        i,body=z.split(':')
        check(i=='1','retention')
        groups.append(bits(int(j)-2 for j in body.split(',')))
    legal=[bits(j-1 for j in w[:w.index(0)]) for w,ok in zip(permutations(range(m+1)),outcome,strict=True) if ok]
    required=[]
    for s in range(1<<m):
        if all(s&z for z in legal) and not any(s&v==v for v in required):required.append(s)
    check(sorted(groups)==required,'flat group inventory')
    return groups
def small(tools,previous):
    counts=Counter()
    for m in range(4):
        sheets=[scope(2,k,list(x)) for k in range(3)
            for x in product([bitword(2,j) for j in range(4)],repeat=m)]
        for a in sheets:group_list(previous,a)
        controls=[]
        for a,b in product(sheets,repeat=2):
            msg=compare(a,b)
            controls.append(('compare '+line(a,b),msg))
            counts['comparisons']+=1
            counts['paired orders']+=factorial(m+1)
            if a[4]==b[4]:counts['every decision identical']+=1
            elif sum(a[4])==sum(b[4]):counts['false tie']+=1
            if len(controls)==2000:test(tools,controls);controls=[]
        if controls:test(tools,controls)
    print('PASS small grid',dict(counts))

def main_pair(tools,previous):
    a,b=sample();req=line(a,b)
    blue=group_list(previous,a);gold=group_list(previous,b)
    check(sorted(blue)==sorted([10,20,24,13]),blue)
    check(sorted(gold)==sorted([18,20,24,11,13]),gold)
    reply=compare(a,b)
    direct=[];different=Counter()
    for w,x,y in zip(permutations(range(6)),a[4],b[4],strict=True):
        s=bits(j-1 for j in w[:w.index(0)])
        i,j=reason(a[3],s),reason(b[3],s)
        check((bool(i),bool(j))==(x,y),'status mismatch')
        direct.append(('order '+req+' '+names(w),f'set {s} blue {i} gold {j}'))
        if x!=y:different[s]+=1
    check(different=={12:12,13:12,17:12,21:12},different)
    test(tools,[('compare '+req,reply)]+direct)
    print('PASS',req,'=>',reply)
    print('PASS 720 paired orders. Changed sets',dict(sorted(different.items())))
    print('Prior reader rule masks',sorted(blue),sorted(gold))
    print('PASS 4 and 5 minimal rules reconstructed from accepted orders')

def large(tools):
    n=17
    # Quote position 2 is a second broad offer. All its peers match nothing.
    # At cap 8 or 9, testing it before the original is necessary and sufficient.
    nblocks=comb(n,8)
    raw=['0'*n]+['1'*n]*(n-1)
    a=(n,8,raw,None,None);b=(n,9,raw,None,None)
    def totals(row):
        hist=[row(i) for i in range(n+1)]
        return display(histogram(hist))+' | '+' '.join(map(display,hist))
    slots=factorial(n);first_only='keeps '+','.join(['1']*nblocks)
    def identical(i):
        stay=slots*i//n
        return slots-stay,0,0,stay
    def versus_zero(i):
        stay=slots*i//n
        both=slots if i==n else 0
        return slots-stay,stay-both,0,both
    def singletons(i):
        stay=slots if i else 0
        both=slots if i==n else 0
        return slots-stay,stay-both,0,both
    c=(n,0,raw,None,None)
    d=(n,1,[bitword(n,((1<<n)-1)^(1<<i)) for i in range(n)],None,None)
    diff='switch 1 1 '+names(probe(n,1))+' | keeps 1'
    test(tools,[('compare '+line(a,b),totals(identical)+' | '+first_only+' | '+first_only),
        ('compare '+line(a,c),totals(versus_zero)+' | '+diff),
        ('compare '+line(d,c),totals(singletons)+' | '+diff)])
    print('PASS three 18-position checks, each with',factorial(18),'possible orders, up to',nblocks,'full selections per policy')

def invalid(tools):
    bad=['','compare','compare 1 1 1 1 1 0','compare 0 0 0 0 1 0 0','compare 1 1 1 1 1 - -',
         'compare 1 1 1 1 1 a b','compare 1 1 1 1 1 0 0 0','compare 0 0 0 0 01 - -',
         'compare 1 1 1 １ 0','compare 1 1 1 1 -2','compare 1 1 1 1 0'+' '*4096,
         'order 0 0 0 0 0','order 1 1 1 1 1 0 0 1,1','order 1 1 1 1 1 0 0 2,0',
         'order 1 1 1 1 1 0 0 1,3','order 0 0 0 0 0 1,','order 0 0 0 0 0 1 1','drop 1 1 1 1 0']
    for i in range(5):
        params=['0']*5;params[i]='18';bad.append('compare '+' '.join(params))
    test(tools,[(k,'invalid') for k in bad])
    print('PASS',len(bad),'invalid requests per build')

if __name__=='__main__':
    with TemporaryDirectory() as td:
        d=Path(td)
        check(sha256((Path(__file__).resolve().parent/'rust/groups.rs').read_bytes()).hexdigest()==
            '8fae0fca64fbb2fd00258259cce201e249db0f3f7836572d105ff824a66250a7','prior reader')
        tools=[build(d,i) for i in [0,3]];prev=build(d,3,'groups')
        invalid(tools);large(tools);main_pair(tools,prev);small(tools,prev)
