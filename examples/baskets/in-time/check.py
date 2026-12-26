"""Test the timed reader against original Rust schedules and explicit Python snapshots."""
from itertools import combinations,permutations,product
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory
from hashlib import sha256
import subprocess


def check(ok,msg):
    if not ok:raise ValueError(msg)

def build(d,opt,srcname='clock'):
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

def keep(tests,live):
    out=['keep']
    for i in sorted(live):
        values=[(len(a),sum(1<<j for j in a)) for a,entries in tests.items() if entries&live=={i}]
        check(values,'removable row')
        out.append(str(i+1)+':'+str(min(values)[1]))
    return ' '.join(out)

def code(values):
    return ','.join(map(str,values)) or '-'

def number(v):return sum(1<<i for i in v)

def deck(t,k):
    # Numeric mask order equals the recursive last-line split of EveryQuote.card.
    return sorted((frozenset(v) for v in combinations(range(t),min(t,k))),key=number)

def question(t,k,words,order,tickets=None):
    mode='issue' if tickets is None else 'audit'
    arg=[] if tickets is None else [code(tickets)]
    return ' '.join([mode,str(t),str(k),code(j+1 for j in order)]+arg+list(words))

def literal(t,k,words,order):
    tests=active(t,k,words)
    public={frozenset(a):owners for a,owners in tests.items()}
    cards=deck(t,k)
    marked=[]
    for i,w in enumerate(words):
        yes={j for j in range(t) if w[j]=='0'}
        marked.append([public[v & yes] for v in cards])
    live=set(order)
    before=[set() for _ in words]
    answer=[0]*len(words)
    for i in order:
        before[i]=live.copy()
        # Remove tentatively and ask all original yes questions.
        if all((live-{i})&yes for yes in tests.values()):
            live.remove(i)
        else:
            answer[i]=next(j+1 for j,owners in enumerate(marked[i]) if owners&live=={i})
    return tests,live,before,marked,answer

def audit(info,tickets,order):
    tests,actual,steps,marked,best=info
    final={i for i,b in enumerate(tickets) if b}
    lost=[(len(a),number(a)) for a,h in tests.items() if not h&final]
    if lost:return 'lost '+str(min(lost)[1])
    redundant=[i for i in final if not any(h&final=={i} for h in tests.values())]
    if redundant:return 'extra '+str(min(redundant)+1)
    if actual!=final:
        # Earliest failing premise in file order, independent of the first wrong tick.
        for i in sorted(final):
            remain=final|set(order[order.index(i):])
            if not any(h&remain=={i} for h in tests.values()):return 'early '+str(i+1)
        raise ValueError('two different answers')
    solved=best.copy()
    for i in sorted(final):
        b=tickets[i]
        if b=='*':continue
        others=marked[i][b-1]-{i}
        for name,within in [('shared',final),('late',steps[i])]:
            if others&within:return f'{name} {i+1} {min(others&within)+1} | '+code(best)
        solved[i]=b
    return 'ok '+code(solved)

def test(progs,items):
    for exe in progs:
        actual=call(exe,[q for q,_ in items])
        for (q,v),got in zip(items,actual,strict=True):check(v==got,(q,v,got))

def sweep(progs,prior):
    count=orders=late=more=total=old_empty=0
    categorical=Counter()
    for t,max_m in enumerate([5,5,4,3]):
        for m in range(max_m+1):
            for k in range(t+2):
                prev=[];batch=[]
                for words in product([bitword(t,x) for x in range(1<<t)],repeat=m):
                    count+=1
                    for order in permutations(range(m)):
                        orders+=1
                        info=literal(t,k,words,order)
                        tests,final,before,marked,answer=info
                        batch.append((question(t,k,words,order),code(answer)))
                        batch.append((question(t,k,words,order,answer),'ok '+code(answer)))
                        old=keep(tests,final)
                        prev.append((encode(t,k,words,order),old))
                        for tok in old.split()[1:]:
                            idx,mask=map(int,tok.split(':'))
                            i=idx-1
                            a=tuple(j for j in range(t) if mask>>j&1)
                            total+=1
                            if tests[a]&before[i]!={i}:
                                late+=1
                                if not mask:old_empty+=1
                                if min(len(v) for v,h in tests.items() if h&before[i]=={i})>len(a):more+=1
                        if m<=3:
                            for f in range(1<<m):
                                claim=['*' if f>>j&1 else 0 for j in range(m)]
                                expect=audit(info,claim,order)
                                check(expect.startswith('ok ')==(f==number(final)),'order equivalence')
                                categorical[expect.split()[0]]+=1
                                batch.append((question(t,k,words,order,claim),expect))
                            for i in sorted(final):
                                for b in range(1,1+len(marked[i])):
                                    offered=answer.copy();offered[i]=b
                                    expect=audit(info,offered,order)
                                    categorical['named-'+expect.split()[0]]+=1
                                    batch.append((question(t,k,words,order,offered),expect))
                test(prior,prev)
                test(progs,batch)
    print('PASS',count,'tables and caps,',orders,'permutations checked with old and new readers.')
    print('CHECK',total,'survivor explanations from the old final-list reader.')
    print('TOO LATE',late,'of which',old_empty,'empty witnesses and',more,'requiring strictly more items then.')
    print('PASS all proposed lists and one-card variants through three quotes',dict(sorted(categorical.items())))

def control(progs):
    claims=[
        ('issue 2 1 1,2 00 01','2,0'),
        ('audit 2 1 1,2 1,0 00 01','late 1 2 | 2,0'),
        ('audit 2 1 2,1 1,0 00 01','ok 1,0'),
        ('audit 2 1 1,2 *,* 00 01','extra 2'),
        ('audit 4 1 1,2,3,4 *,*,*,0 0011 0101 0110 1001','early 1'),
        ('audit 4 1 4,1,2,3 *,*,*,0 0011 0101 0110 1001','ok 2,3,4,0'),
        ('audit 4 1 4,1,2,3 1,3,4,0 0011 0101 0110 1001','shared 1 2 | 2,3,4,0'),
        ('audit 4 2 4,1,2,3 *,*,*,0 0011 0101 0110 1001','lost 6')]
    test(progs,claims)
    for q,x in claims:print(q,'=>',x)
    words=['0'*17]*64
    large=[]
    for k in (0,8,9,17):
        for order in (list(range(64)),list(reversed(range(64)))):
            reply=[0]*64;reply[order[-1]]=1
            large.append((question(17,k,words,order),code(reply)))
            large.append((question(17,k,words,order,reply),'ok '+code(reply)))
    test(progs,large)
    bad=['','run 0 0 -','issue 2 1 - 00','issue 1 1 1,1 0 0','audit 2 1 1 3 11','audit 2 1 1 - 00',
         'audit 2 2 1 2 00','issue 2 2 1,2 00','issue 2 18 1 01','issue 18 1 -','issue 01 1 1 0',
         'issue 3 1 1 00','audit 2 1 1 01 00','audit 2 1 1 １ 00','audit 2 1 1 0,1 00',
         'issue 1 0 1 2','issue 0 0 1 0','issue 1 1 0 1','issue 1 1 - '+'1 '*65]
    test(progs,[(q,'invalid') for q in bad])
    print('PASS',len(claims),'route examples,',len(large),'large cases and',len(bad),'refusals per build.')

if __name__=='__main__':
    with TemporaryDirectory() as td:
        d=Path(td)
        check(sha256((Path(__file__).resolve().parent/'rust/orders.rs').read_bytes()).hexdigest()==
              '37b6fd2aa984e834eefd9e83c3df5afcf26f9d17d55b646ddf872918e255b672','old reader')
        tools=[build(d,k) for k in (0,3)]
        old=[build(d,k,'orders') for k in (0,3)]
        control(tools)
        sweep(tools,old)
