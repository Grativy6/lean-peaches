"""Compare an overlap-aware checklist with explicit selections and independent earlier readers."""
from math import prod
from itertools import combinations,product
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory
from hashlib import sha256
import subprocess


def check(ok,msg):
    if not ok:raise ValueError(msg)

def build(d,opt,srcname='copies'):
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

def names(order):return ','.join(str(i+1) for i in order) or '-'
def test(progs,requests):
    for exe in progs:
        results=call(exe,[q for q,_ in requests])
        for (q,expected),actual in zip(requests,results,strict=True):check(expected==actual,(q,expected,actual))



def masks(m,d):
    return [tuple(i for i in range(m) if g>>i&1) for g in d]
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

def counts(m,d):
    fam=masks(m,d)
    hist=Counter(map(collect,product(*fam)))
    lines=minimal(m,d)
    cost=prod(map(len,fam))
    copies={s:hist[s] for s in lines}
    check(all(copies[s]==prod((r&s).bit_count() for r in d) for s in lines),'multiplicity')
    repeats=sum(v-1 for v in copies.values())
    wasted=sum(n for s,n in hist.items() if s not in lines)
    check(cost==len(lines)+repeats+wasted,'partition')
    return (cost,len(lines),repeats,wasted),copies

def cause(m,d):
    fam=masks(m,d)
    if 0 in d:return 'empty '+str(d.index(0)+1)
    for i,s in enumerate(fam):
        for j,z in enumerate(fam):
            if i==j or len(s)<2 or not set(s)&set(z):continue
            x=min(set(s)&set(z));y=min(set(s)-{x})
            tpl=[min(g) for g in fam];tpl[j]=x
            def take(a):
                tpl[i]=a
                code=sum(g.index(tpl[p])*prod(map(len,fam[p+1:])) for p,g in enumerate(fam))
                return code,collect(tpl)
            first,A=take(y);second,B=take(x)
            check(first!=second and B&A==B,'inclusion')
            return f'fork {i+1} {j+1} {x+1} {y+1} {first} {second} {A} {B}'
    return 'exact'

def prior_query(m,d):
    # Each rival group is one visible item. A missing row is handled separately.
    cols=[bitword(len(d),0)]
    for i in range(m):cols.append(bitword(len(d),sum(1<<j for j,v in enumerate(d) if not (v>>i&1))))
    return ' '.join(['groups',str(len(d)),'1','1',*cols])
def prior_message(lines):
    # The prior quote-list reader displays shortest first, then lexical ID vectors.
    # This is a display order for sets, separate from a mixed-radix selection ID.
    lines=sorted(lines,key=lambda s:(s.bit_count(),tuple(i for i in range(s.bit_length()) if s>>i&1)))
    tail=''.join(' 1:'+','.join(str(j+2) for j in range(s.bit_length()) if s>>j&1) for s in lines)
    return 'ok '+str(max((s.bit_count() for s in lines),default=0))+' |'+tail

def listing(copies):
    return ' '.join(f'{s}:{v}' for s,v in copies.items()) or '-'
def audit(totals,reason):
    return ' '.join(map(str,totals))+' | '+reason

def shrink(d,s,m):
    for i in range(m):
        smaller=s&~(1<<i)
        if all(r&smaller for r in d):s=smaller
    return s
def lookup(m,d):
    fam=masks(m,d);choices=list(product(*fam))
    ids={}
    for i,x in enumerate(choices):ids.setdefault(collect(x),[]).append(i)
    out={}
    for j,x in enumerate(choices):
        s=collect(x);a=shrink(d,s,m)
        z=ids[a][0]
        out[j]=f'id {j} names {names(x)} raw {s} minimal {a} first {z} copies {len(ids[a])}'
    return ids,out
def grid(exes,groups):
    stats=Counter();batch=[];old=[]
    for m in range(5):
        for n in range(5):
            for d in product(range(1<<m),repeat=n):
                price,lines=counts(m,d);w=cause(m,d)
                check((w.startswith('fork'))==(price[0]>price[1]),'sign')
                batch.extend([(ask('list',m,d),listing(lines)),(ask('audit',m,d),audit(price,w))])
                if n>0:old.append((prior_query(m,d),prior_message(lines)))
                stats['tables']+=1;stats['selections']+=price[0]
                stats[w.split()[0]]+=1
                if w=='exact' and any(a&b for a,b in combinations(d,2)):stats['harmless sharing']+=1
                if len(batch)>4000:
                    test(exes,batch);test([groups],old);batch.clear();old.clear()
    if batch:test(exes,batch)
    if old:test([groups],old)
    print('PASS exhaustive ordered rows',dict(stats))

def addresses(exes):
    cases=[(m,d) for m in range(4) for n in range(4) for d in product(range(1<<m),repeat=n)]
    cases+=[(5,(19,12,22,24)),(5,(14,17,22,24)),(3,(3,6,5)),(5,(31,31,31,31))]
    checks=[];count=0;local=0
    for m,d in cases:
        ids,rows=lookup(m,d)
        for j,r in rows.items():checks.append((ask('trace',m,d,j),r));count+=1
        checks.append((ask('trace',m,d,len(rows)),'invalid'))
        for v in range(1<<m):
            if v in minimal(m,d):
                for z,j in enumerate(ids[v]):
                    checks.append((ask('copies',m,d,v,z),rows[j]));local+=1
                checks.append((ask('copies',m,d,v,len(ids[v])),'invalid'))
            else:checks.append((ask('copies',m,d,v,0),'invalid'))
    test(exes,checks)
    print('PASS global and local addresses',len(cases),'sheets',count,'global',local,'restricted',len(checks),'queries')

def large(exes,book):
    a=[(1<<17)-1]*320
    b=[3,5,6]*100
    c=[7<<(3*i) for i in range(5)]+[3<<15]
    expected=[(17,a,(17**320,17,0,17**320-17)),
              (3,b,(2**300,3,3*(2**100-1),2**300-3*2**100)),
              (17,c,(486,486,0,0))]
    cases=[]
    for m,d,p in expected:cases.append((ask('audit',m,d),audit(p,cause(m,d))))
    cases.append((ask('list',17,c),'limit'))
    for z in (0,17**320-1):
        x=0 if z==0 else 16
        ident='id '+str(z)+' names '+names([x]*320)+f' raw {1<<x} minimal {1<<x} first {z} copies 1'
        cases.append((ask('trace',17,a,z),ident))
        cases.append((ask('copies',17,a,1<<x,0),ident))
    for q in [0,17,2**100-1]:
        reversed_digits=bin(q)[2:].zfill(100)
        choice=[x for digit in reversed_digits for x in [int(digit),0,1]]
        address=int(''.join('100' if digit=='1' else '000' for digit in reversed_digits),2)
        expected_msg=f'id {address} names {names(choice)} raw 3 minimal 3 first 0 copies {2**100}'
        cases.extend([(ask('copies',3,b,3,q),expected_msg),(ask('trace',3,b,address),expected_msg)])
    cases.append((ask('trace',17,a,17**320),'invalid'))
    test(exes,cases)
    print('PASS high products',len(cases),'requests, max digits',len(str(17**320)),'including a 486-line list limit')
    # Check that IDs in the earlier, disjoint product book mean the same thing.
    checks=[];before=[]
    for n in range(1,9):
        d=[(1<<i)|(1<<(i+n)) for i in range(n)]
        ids,rows=lookup(2*n,d)
        mapping=names(list(range(n))*2)
        for z,reply in rows.items():
            checks.append((ask('trace',2*n,d,z),reply))
            w=[int(x)+1 for x in reply.split()[3].split(',')]
            probe=[i for i in range(2,2*n+2) if i not in w]+[1]+sorted(w)
            before.append((f'page {n} 1 {mapping} {z}','members '+','.join(map(str,w))+' only '+','.join(map(str,probe))))
    test(exes,checks);test([book],before)
    print('PASS same disjoint rule IDs in both readers',len(before))

def bad(exes):
    queries=['','report 0','audit','audit 18','audit 1 2','audit 1 -','audit 2 01','audit 0 1',
        'trace 0','trace 1 +1 1','trace 2 01 3','trace 2 0 0','trace 2 2 3','trace 2 -1 3',
        'copies 1 2 0 1','copies 3 7 0 7','copies 3 0 0 7','copies 2 1 1 3','reason 2 4',
        'reason ２ 2','trace 1 '+'1'*513+' 1','audit 0'+' '*4096,'audit 1'+' 1'*321]
    test(exes,[(x,'invalid') for x in queries])
    print('PASS',len(queries),'invalid requests per build')

if __name__=='__main__':
    with TemporaryDirectory() as td:
        d=Path(td)
        for name,h in [('groups','8fae0fca64fbb2fd00258259cce201e249db0f3f7836572d105ff824a66250a7'),
                       ('book','637a08001ad5c1840383154abb72cc3a58ec250b32bb1df6c325e73c5135591c')]:
            check(sha256((Path(__file__).resolve().parent/'rust'/(name+'.rs')).read_bytes()).hexdigest()==h,'prior reader')
        exes=[build(d,i) for i in (0,3)]
        groups,book=(build(d,3,s) for s in ['groups','book'])
        bad(exes);large(exes,book);addresses(exes);grid(exes,groups)
