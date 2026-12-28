"""Replay one missing rule or one missing name against literal checklists and every small order."""
from math import factorial,prod
from itertools import permutations,product
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory
from hashlib import sha256
import subprocess


def check(ok,msg):
    if not ok:raise ValueError(msg)

def build(d,opt,srcname='edits'):
    src=Path(__file__).resolve().parent/'rust'/(srcname+'.rs')
    exe=d/f'{srcname}{opt}'
    subprocess.run(['rustc','-Dwarnings','--edition=2021','-C','overflow-checks=yes','-C',f'opt-level={opt}',src,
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

def names(order):return ','.join(str(i+1) for i in order) or '-'
def test(progs,requests):
    for exe in progs:
        results=call(exe,[q for q,_ in requests])
        for (q,expected),actual in zip(requests,results,strict=True):check(expected==actual,(q,expected,actual))



def ask(cmd,m,d,*args):
    return ' '.join(map(str,[cmd,m,*args,*d]))
def collect(w):
    return sum(1<<i for i in set(w))
def minimal(m,d):
    # Try every group. Keep it if no proper successful subset is present.
    ans=[]
    for u in range(1<<m):
        if all(u&g for g in d) and not any((v&u)==v for v in ans):
            ans.append(u)
    return ans


def ones(m,s):return [j for j in range(1,m+1) if s>>(j-1)&1]
def weight(m,s):return factorial(s.bit_count())*factorial(m-s.bit_count())
def trail(m,u):return [*ones(m,~u),0,*ones(m,u)]
def tag(j):return 1<<(j-1) if j else 0

def ledger(m,d):
    # Write down all the required groups first, then change one line at a time.
    groups=minimal(m,d)
    edits={(s,j):[] for s in groups for j in [0,*ones(m,s)]}
    passed=0
    for u in range(1<<m):
        failed=[s for s in groups if s&u==s]
        good=any(not u&r for r in d)
        check(good==(not failed),'coverage')
        if good:
            passed+=weight(m,u)
            for s in groups:
                if (s&~u).bit_count()==1:
                    j=(s&~u).bit_length()
                    edits[s,j].append(u)
        elif len(failed)==1:edits[failed[0],0].append(u)
    return passed,groups,edits
def report(m,data):
    passed,groups,edits=data
    item=lambda s,j:sum(weight(m,v) for v in edits[s,j])
    lines=[str(s)+':'+str(item(s,0))+''.join(f',{j}={item(s,j)}' for j in ones(m,s)) for s in groups]
    return f'all {factorial(m+1)} pass {passed} rules {len(groups)} |'+' '.join(lines)

def case(m,s,j,data):
    affected=data[2][s,j]
    base=s^tag(j)
    check(base in affected,'least waiting set')
    extra=next((x for x in ones(m,~base) if (base|tag(x)) in affected),0)
    check(bool(extra)==(len(affected)>1),'one-step test')
    q=sum(weight(m,u) for u in affected)
    cost=weight(m,base)
    check(cost<=q and ((extra==0)==(cost==q)),'exact floor')
    return dict(effect='refuse' if j else 'admit',price=q,floor=cost,base=base,
                order=trail(m,base),extra=extra)

def detail(t):
    return ('{effect} {price} floor {floor} base {base} order '.format(**t)+
            names(t['order'])+' extra '+str(t['extra']))

def tables(tools,old):
    stats=Counter();offers=[];prior=[]
    def flush():
        test(tools,offers)
        for k,out in zip(prior,call(old,[row[0] for row in prior]),strict=True):
            check(out==k[1],('prior groups',k,out))
        prior.clear();offers.clear()
    for m in range(5):
        for n in range(5):
            for d in product(range(1<<m),repeat=n):
                data=ledger(m,d)
                passed,groups,edits=data
                stats['families']+=1
                stats['rules']+=len(groups)
                offers.append((ask('all',m,d),report(m,data)))
                mult=['%d:%d'%(s,prod((s&v).bit_count() for v in d)) for s in groups]
                prior.append((ask('list',m,d),' '.join(mult) or '-'))
                for s,j in edits:
                    v=case(m,s,j,data)
                    offers.append((ask('price',m,d,s,j),detail(v)))
                    stats['trim' if j else 'drop']+=1
                    if v['price']==v['floor']:stats['at floor']+=1
                    if j:check(all((u^tag(j)) in edits[s,j] for u in edits[s,0]),'move one rival')
                if len(offers)>=4000:flush()
    if offers:flush()
    print('PASS all small families',dict(stats),flush=True)

def replay(m,d,w):
    active=set(w)
    for j in w:
        if all(any(h==0 or (r&tag(h)) for h in active-{j}) for r in d):
            active.remove(j)
    return active=={0}

def outcome(m,d,groups,s,j,w):
    # An independent edit of a flat list. Leave an empty line in place if
    # its only permitted name has gone. It can no longer be satisfied.
    after=[g for g in groups if g!=s]
    if j:after.append(s^tag(j))
    before=w[:w.index(0)]
    allowed=all(any(g&tag(x) for x in before) for g in after)
    yes=replay(m,d,w)
    check(yes<=allowed if not j else allowed<=yes,'direction')
    waiting=sum(tag(i) for i in w[w.index(0)+1:])
    return waiting,yes,allowed

def literal(tools,prior):
    items=0;orders=0;edits=0;queries=0
    demos=[(5,[19,12,22,24]),(5,[14,17,22,24]),(5,[9,18,4]),(4,[1,2,4,8]),(3,[7]),(1,[1]),(0,[])]
    for m,d in demos:
        if m:
            flags=[bitword(len(d),sum(1<<i for i,g in enumerate(d) if not g&tag(j))) for j in range(1,m+1)]
            text=' '.join(map(str,['compare',len(d),1,len(d),1,m,*flags,*flags]))
            msg=call(prior,[text])[0]
            old=list(map(int,msg.split(' | ')[0].split(',')))
        data=ledger(m,d)
        a,groups,choices=data
        if m:check(old==[factorial(m+1)-a,0,0,a],'same-score reader')
        items+=1;orders+=factorial(m+1);edits+=len(choices)
        cases=[]
        for (s,j),masks in choices.items():
            diff=0
            for w in permutations(range(m+1)):
                u,x,y=outcome(m,d,groups,s,j,w)
                check((x!=y)==(u in masks),'waiting-set price')
                diff+=int(x!=y)
                cases.append((ask('order',m,d,s,j,names(w)),f'waiting {u} before {int(x)} after {int(y)}'))
            check(diff==case(m,s,j,data)['price'],'edit count')
        queries+=len(cases)
        test(tools,cases)
        print('PASS literal',ask('all',m,d),'=>',report(m,data))
    print('PASS',items,'ledgers,',orders,'orders,',edits,'edits and',queries,'edited schedules per build')

def large(tools):
    m=17;all_mask=(1<<m)-1
    rows=[7]+[3<<i for i in range(3,m,2)]
    tests=[]
    def compare(d,s,j,value):
        output=call(tools[0],[ask('price',m,d,s,j)])[0]
        check(output.startswith(('refuse' if j else 'admit')+' '+str(value)+' floor '),output)
        tests.append((ask('price',m,d,s,j),output))
    compare([all_mask],1,0,factorial(16))
    compare([all_mask],1,1,factorial(17))
    compare([1<<j for j in range(m)],all_mask,0,factorial(17))
    compare([1<<j for j in range(m)],all_mask,17,factorial(16))
    s=sum(g&-g for g in rows)
    compare(rows,s,0,factorial(m-len(rows))*factorial(len(rows)))
    for j in ones(m,s):
        size=3 if j<=3 else 2
        price=factorial(m+1)*factorial(size)*factorial(len(rows)-1)//factorial(len(rows)+size)
        compare(rows,s,j,price)
    test(tools,tests)
    print('PASS',len(tests),'seventeen-rival prices checked against fixed and disjoint-block formulas over',factorial(18),'orders')

def invalid(tools):
    bad=['','all','all -1','all 18','all 1 2','all 2 01','all ２','all 0'+' '*4096,'all 1'+' 1'*321,
         'price 2 4 1 3','price 2 1 2 1','price 1 1 2 1','price 01 1 1 1',
         'order 2 1 0 1,2,2 1','order 2 1 0 1,2 1','order 1 1 0 0,2 1',
         'order 1 1 0 1,2,1 1','order 0 0 0 1,1','order 1 1 0 1,3 1','order 0 0 0 1,','no 0']
    test(tools,[(f,'invalid') for f in bad]+[('price 2 3 0 1','not-minimal'),('order 2 1 0 1,2,3 3 2','not-minimal')])
    print('PASS',len(bad),'malformed requests and two inapplicable edits per build')

if __name__=='__main__':
    with TemporaryDirectory() as td:
        root=Path(td)
        for name,val in [('copies','48af09247062b7dd9eb976f036fd37f32a147b46bd9310e9e7a7440d1b114e89'),
                         ('compare','d2cc438bb7c5a27b933e158d93b9d70ab39d36f88bd013fab9ab0f495a2fc9b1')]:
            check(sha256((Path(__file__).resolve().parent/'rust'/(name+'.rs')).read_bytes()).hexdigest()==val,'prior source')
        tools=[build(root,i) for i in (0,3)]
        prev=build(root,3,'copies');prior=build(root,3,'compare')
        invalid(tools);large(tools);literal(tools,prior);tables(tools,prev)
