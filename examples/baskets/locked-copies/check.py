"""Cross-check structural plans against literal completions and a separate schedule evaluator."""
from itertools import product
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory
from hashlib import sha256
import subprocess


def check(ok,msg):
    if not ok:raise ValueError(msg)

def build(d,opt,srcname='slots'):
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


def names(v):return ','.join(map(str,v)) or '-'

def ask(k,p,a,w,l,after=None):
    core=f'{k} {p} {a} {names(w)} '+(''.join(map(str,l)) or '-')
    return 'audit '+core if after is None else 'check '+core+' '+names(after)

def assess(k,p,a,w,l):
    fixed={v for v,x in zip(w,l,strict=True) if x}
    missing=sorted(set(range(1,k+1))-set(w))
    gaps=len(set(range(1,k+1))-fixed)
    occupied=set(fixed)
    spare=[];bad=[];locked=[]
    for i,(v,x) in enumerate(zip(w,l,strict=True),1):
        if not v:
            bad.append(i)
            if x:locked.append(i)
        elif not x:
            if v>k or v in occupied:spare.append(i)
            else:occupied.add(v)
    free=l.count(0);b=len(bad);m=len(missing)
    score=sum(y for t,y in [(locked,1),(free+a<gaps,2),(p<b,4),(p+a<m,8)] if t)
    out=dict(free=free,gaps=gaps,missing=missing,bad=bad,locked=locked,score=score)
    if not locked:
        total=max(b,m);first=max(0,gaps-free);last=total-b
        check(first<=last,'tradeoff')
        out.update(total=total,min_old=b,min_new=first,max_new=last)
        if not score:
            old=max(b,m-a);new=total-old
            check(old<=p and first<=new<=a,'selected budgets')
            dest=list(w)+[0]*new
            work=bad+spare[:old-b]+list(range(len(w)+1,len(dest)+1))
            for j,i in enumerate(work):dest[i-1]=missing[j] if j<m else k+1
            out.update(used_old=old,used_new=new,plan=dest)
            check(evaluate(k,p,a,w,l,dest)==f'fits old {old} new {new}','internal plan')
    return out

def evaluate(k,p,a,w,l,y):
    if len(y)<len(w):return 'short'
    for i,v in enumerate(y):
        if i<len(w) and l[i] and v!=w[i]:return f'lock {i+1}'
        if not v:return f'bad {i+1}'
    need=set(range(1,k+1))-set(y)
    if need:return f'missing {min(need)}'
    edits=sum(x!=z for x,z in zip(w,y))
    more=len(y)-len(w)
    status='fits' if edits<=p and more<=a else 'budget'
    return f'{status} old {edits} new {more}'

def message(r):
    msg='score {score} free {free} gaps {gaps}'.format(**r)
    msg+=' bad '+names(r['bad'])+' missing '+names(r['missing'])+' locked '+names(r['locked'])
    if r['locked']:return msg+' impossible'
    msg+=' total {total} oldMin {min_old} newRange {min_new}..{max_new}'.format(**r)
    if 'plan' in r:
        msg+=' use {used_old} {used_new} plan '.format(**r)+names(r['plan'])
    return msg

def drive(progs,tests):
    for exe in progs:
        result=call(exe,[q for q,_ in tests])
        for (q,want),got in zip(tests,result,strict=True):check(want==got,(q,got,want))
    tests.clear()

def literal(progs):
    stats=Counter();codes=Counter();tests=[]
    for k in range(4):
        need=set(range(1,k+1))
        for n in range(4):
            # Enumerate every possible final word, keeping only words meeting all requirements.
            good=[set() for _ in range(k+1)]
            for z in range(k+1):
                for word in product(range(1,k+2),repeat=n+z):
                    stats['examined targets']+=1
                    if need.issubset(word):good[z].add(word[:n])
            for w in product(range(k+2),repeat=n):
                stats['records']+=1
                possible=[{sum(1<<i for i,(x,y) in enumerate(zip(w,v,strict=True)) if x!=y)
                           for v in entries} for entries in good]
                for f in range(1<<n):
                    stats['locks']+=1
                    l=[f>>i&1 for i in range(n)]
                    costs=[(min((q.bit_count() for q in qs if not q&f),default=None),z)
                           for z,qs in enumerate(possible)]
                    pairs=[(cost,z) for cost,z in costs if cost is not None]
                    pareto=[(p,a) for p,a in pairs if all(q>p or r>a or (p,a)==(q,r) for q,r in pairs)]
                    for p,a in product(range(n+1),range(k+1)):
                        v=assess(k,p,a,w,l)
                        codes[v['score']]+=1
                        option=[(q,r) for q,r in pairs if q<=p and r<=a]
                        check(bool(option)==('plan' in v)==(v['score']==0),'feasibility')
                        check(bool(pareto)==(not v['locked']),'veto')
                        if pareto:
                            check(pareto==[(v['total']-z,z) for z in range(v['min_new'],v['max_new']+1)],'complete frontier')
                        tests.append((ask(k,p,a,w,l),message(v)))
                        if option:
                            best=min(option)
                            check(best==(v['used_old'],v['used_new']),'minimum changes')
                            q,r=best
                            tests.append((ask(k,p,a,w,l,v['plan']),f'fits old {q} new {r}'))
                            stats['plans']+=1
                        if len(tests)>=4000:drive(progs,tests)
                        stats['budgets']+=1
    drive(progs,tests)
    print('PASS exact completions',dict(stats),flush=True)
    print('PASS failure masks',dict(sorted(codes.items())),flush=True)

def challenge(progs):
    tests=[];kinds=Counter()
    for k in range(3):
        for n in range(3):
            for w in product(range(k+2),repeat=n):
                for l in product(range(2),repeat=n):
                    for r in range(4):
                        for plan in product(range(k+2),repeat=r):
                            for p,a in [(0,0),(n,3)]:
                                reply=evaluate(k,p,a,w,l,plan);kinds[reply.split()[0]]+=1
                                tests.append((ask(k,p,a,w,l,plan),reply))
                        if len(tests)>4000:drive(progs,tests)
    drive(progs,tests)
    print('PASS supplied plan verdicts',sum(kinds.values()),dict(kinds))

def boundaries(progs):
    tests=[]
    for p,a,l,mask in [(1,1,[0,0,0,1],1),(2,0,[1,1,0,0],2),
                       (0,2,[0]*4,4),(1,0,[0]*4,8)]:
        v=assess(4,p,a,[1,1,2,0],l)
        check(v['score']==mask,'separate cause')
        tests.append((ask(4,p,a,[1,1,2,0],l),message(v)))
    for k in [0,1,17,136,4096]:
        for w,l,p,a in [([],[],0,k),([0]*k,[0]*k,k,0),([0]*k,[1]*k,k,k),
                        ([1]*k,[1]*k,0,k),([k+1]*k,[0]*k,0,k),
                        (list(range(1,k+1)),[1]*k,0,0)]:
            r=assess(k,p,a,w,l)
            tests.append((ask(k,p,a,w,l),message(r)))
            if 'plan' in r:
                tests.append((ask(k,p,a,w,l,r['plan']),evaluate(k,p,a,w,l,r['plan'])))
    qty=len(tests)
    drive(progs,tests)
    print('PASS four independent obstacles and boundary cases through 4096 required types,',qty,'queries')
    invalid=['','audit 4','audit 1 0 -1 - -','audit 1 0 0 0 -','audit 0 0 0 0 1,0','check 1 1 1 1 0',
        'audit 2 1 0 1 00','audit 1 0 0 1 2','audit 1 0 0 3 1','audit 0 0 0 0 0 tail',
        'audit 01 1 1 1 1','audit 1 0 1 01 1','audit 1 0 1 1,,1 010','run 2 1 0 2,1 11',
        'audit 4097 1 1 0 0','audit 2 4097 1 0 0','audit 2 0 4097 0 0','audit 1 0 0 0 ０',
        'audit 1 0 0 1 1'+' '*65536,'audit 0 0 0 '+names([0]*4097)+' '+'0'*4097,
        'check 0 0 1 - - '+names([1]*8193),'check 0 0 1 - - 2','audit 1 2 3 18446744073709551616 0']
    drive(progs,[(q,'invalid') for q in invalid])
    print('PASS',len(invalid),'invalid requests per build')

if __name__=='__main__':
    with TemporaryDirectory() as td:
        tools=[build(Path(td),i) for i in (0,3)]
        literal(tools)
        challenge(tools)
        boundaries(tools)
