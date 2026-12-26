"""Compare a compact rule book with actual quote removals and an explicit prior reader."""
from math import comb,factorial,prod
from itertools import combinations,permutations,product
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory
from hashlib import sha256
import subprocess


def check(ok,msg):
    if not ok:raise ValueError(msg)

def build(d,opt,srcname='book'):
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



def blocks(t,k,p):
    return [tuple(j+1 for j,b in enumerate(p) if b==v) for v in range(comb(t,min(t,k)))]

def cards(t,k):
    return sorted(sum(1<<i for i in x) for x in combinations(range(t),min(t,k)))

def literal(t,k,p):
    selections=cards(t,k)
    return [bitword(t,0)]+[bitword(t,(1<<t)-1-selections[b]) for b in p]

def sheet(t,k,p):
    return f'{t} {k} '+names(p)

def probe(m,line):
    return [j for j in range(1,m+1) if j not in line]+[0]+sorted(line)

def expected(t,k,p,w,lines=None):
    fam=blocks(t,k,p)
    if lines is None:lines=list(product(*fam))
    before=set(w[:w.index(0)])
    wrong=[(i,x) for i,x in enumerate(lines) if before.isdisjoint(x)]
    clear=[i for i,g in enumerate(fam) if before.issuperset(g)]
    check(bool(clear)==(not wrong),'complete group criterion')
    tail='clear '+str(clear[0]+1) if clear else 'first '+str(wrong[0][0])+' '+names(wrong[0][1])
    return f'total {len(lines)} missed {len(wrong)} '+tail,wrong

def table(t,k,p,new,old,stats,follow=True):
    # Compare the earlier program's minimal clauses against all selections.
    fmt=sheet(t,k,p)
    words=literal(t,k,p)
    previous=f'{t} {k} 1 '+' '.join(words)
    tests=active(t,k,words)
    m=len(p)
    fam=blocks(t,k,p);n=len(fam)
    lines=list(product(*fam))
    responses=call(old,['groups '+previous])
    fields=responses[0].split()
    check(fields[:3]==['ok',str(n if lines else 0),'|'],fields)
    want={'1:'+names(sorted(row)) for row in lines}
    check(set(fields[3:])==want and len(fields[3:])==len(want),'explicit book')
    stats['tables']+=1;stats['lines']+=len(lines)
    cases=[]
    for z,line in enumerate(lines):
        only=probe(m,line)
        check(greedy(tests,only)!={0},'literal challenge')
        failed=expected(t,k,p,only,lines)[1]
        check(failed==[(z,line)],'one failure')
        cases.append((f'page {fmt} {z}',f'members {names(line)} only {names(only)}'))
        cases.append((f'rank {fmt} '+names(reversed(line)),f'global {z}'))
    for w in permutations(range(m+1)):
        msg,wrong=expected(t,k,p,w,lines)
        check((greedy(tests,w)=={0})==(not wrong),'different ending')
        stats['schedules']+=1;stats['clear' if not wrong else 'blocked']+=1
        cases.append((f'review {fmt} '+names(w),msg))
        if follow:
            for r,(z,row) in enumerate(wrong):
                cases.append((f'missed {fmt} '+names(w)+f' {r}',f'global {z} members '+names(row)))
                stats['local lookups']+=1
        if len(cases)>15000:test(new,cases);cases.clear()
    test(new,cases)

def small(new,old):
    stats=Counter()
    for n in range(1,5):
        for d in product(range(1,4),repeat=n):
            if sum(d)>6:continue
            p=[i for j in range(max(d)) for i,x in enumerate(d) if x>j]
            table(n,1,p,new,old,stats)
    check(stats['tables']==44 and stats['schedules']==100310 and stats['lines']==159,'pilot family')
    print('PASS duplicate blocks',dict(stats))
    other=Counter()
    for t,k in [(0,0),(0,1),(1,0),(2,1),(2,2),(2,3),(3,2),(4,2)]:
        n=comb(t,min(t,k))
        for m in range(5 if n<=3 else 4):
            for p in product(range(n),repeat=m):table(t,k,p,new,old,other)
    table(4,2,[5,2,4,0,1,3],new,old,other)
    print('PASS short tables including empty and missing blocks',dict(other))

def difficult(t,k,p,new,old):
    fam=blocks(t,k,p);fmt=sheet(t,k,p);n=len(fam);m=len(p)
    sizes=[len(x) for x in fam];cost=prod(sizes)
    check(cost>2**128,'need exact wide arithmetic')
    previous=f'{t} {k} 1 '+' '.join(literal(t,k,p))
    out=call(old,['groups '+previous])[0]
    check(out=='limit',out)
    def locate(z):
        result=[]
        for group in fam:
            stride=prod(sizes[len(result)+1:])
            q,z=divmod(z,stride)
            result.append(group[q])
        return result
    checks=[(f'page {fmt} {cost}','invalid')]
    inspect=[]
    for z in [0,1,17,42,2**128-1,2**128,cost//3,cost//2,cost-2,cost-1]:
        solution=locate(z);w=probe(m,solution)
        checks.extend([(f'page {fmt} {z}',f'members {names(solution)} only {names(w)}'),
          (f'rank {fmt} {names(sorted(solution))}',f'global {z}'),
          (f'review {fmt} {names(w)}',f'total {cost} missed 1 first {z} {names(solution)}'),
          (f'missed {fmt} {names(w)} 0',f'global {z} members {names(solution)}'),
          (f'missed {fmt} {names(w)} 1','invalid')])
        inspect.append((f'inspect {t} {k} 1 1 {names(sorted(solution))} '+' '.join(literal(t,k,p)),w))
    for (req,w),ans in zip(inspect,call(old,[v[0] for v in inspect]),strict=True):
        check(ans.startswith('essential '+names(w)+' |'),(req[:50],ans[:150]))
    allrows=list(range(m+1))
    checks.append((f'review {fmt} {names(allrows)}',f'total {cost} missed {cost} first 0 {names(locate(0))}'))
    for z in [2**128,cost-1]:
        checks.append((f'missed {fmt} {names(allrows)} {z}',f'global {z} members {names(locate(z))}'))
    for group in [0,n-1]:
        seq=list(fam[group])+[i for i in allrows if i not in fam[group]]
        checks.append((f'review {fmt} '+names(seq),f'total {cost} missed 0 clear {group+1}'))
    test(new,checks)
    print('PASS',t,'items, cap',k,'quotes',m+1,'groups',n,'total',cost,'checks',len(checks),'earlier inspector',len(inspect))

def bad_inputs(new):
    raw='review 2 1 1,2 1,2,3'
    bad=['','none','x 1 1 1 1','review 1 1 - -','page 0 0 - 0',
     raw+' 0',raw[:-2],raw.replace('1,2,3','1,1,2'),raw.replace('1,2,3','0,1,2'),
     'page 2 1 1,2 1','rank 2 1 1,2 2,2','rank 2 1 1,2 3,1','rank 2 1 1,1 2,3',
     'page 4 1 - 0','page 17 4 1 0','page 18 1 1 0','page 1 18 1 0',
     'rank 2 1 1,3 2,3','missed 2 1 1,2 1,2,3 1','missed 2 1 1,2 2,3,1 0',
     'missed 2 1 1,2 1,2,3 -1','page 1 1 1 00','page 1 1 1 ０','page 1 1 1 '+'1'*65,
     'page 1 1 '+','.join(['1']*320)+' 0','page 1 1 01 0','page 1 1 1 +0',
     'page 1 1 1 0'+' '*32768,'rank 0 0 - -','page 1 1 1 0 1']
    test(new,[(x,'invalid') for x in bad])
    print('PASS',len(bad),'invalid requests per build')

if __name__=='__main__':
    with TemporaryDirectory() as td:
        d=Path(td)
        check(sha256((Path(__file__).resolve().parent/'rust/groups.rs').read_bytes()).hexdigest()==
            '8fae0fca64fbb2fd00258259cce201e249db0f3f7836572d105ff824a66250a7','pinned reader')
        new=[build(d,i) for i in (0,3)]
        old=build(d,3,'groups')
        bad_inputs(new)
        difficult(17,2,list(range(136))*2,new,old)
        difficult(15,2,list(range(105))*3,new,old)
        difficult(16,2,list(range(120))*2+list(range(79)),new,old)
        small(new,old)
