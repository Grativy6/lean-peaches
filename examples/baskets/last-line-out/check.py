"""Compare the compiled batch reader with literal orders, all subbatches and the earlier single-edit reader."""
from math import factorial
from itertools import permutations,product
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory
from hashlib import sha256
import subprocess


def check(ok,msg):
    if not ok:raise ValueError(msg)

def build(d,opt,srcname='batches'):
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

def names(order):return ','.join(str(i+1) for i in order) or '-'
def test(progs,requests):
    for exe in progs:
        results=call(exe,[q for q,_ in requests])
        for (q,expected),actual in zip(requests,results,strict=True):check(expected==actual,(q,expected,actual))



def ask(cmd,m,d,*args):
    return ' '.join(map(str,[cmd,m,*args,*d]))

def bits(v):return [i for i in range(v.bit_length()) if v>>i&1]
def order_for(m,u):
    return [*[i+1 for i in range(m) if not u>>i&1],0,*[i+1 for i in bits(u)]]
def review(d,w):
    head=w[:w.index(0)]
    f=0
    for i,rule in enumerate(d):
        if not any(rule>>(h-1)&1 for h in head):f|=1<<i
    u=sum(1<<(h-1) for h in w[w.index(0)+1:])
    return u,f

def step(d,t,w):
    u,f=review(d,w)
    v='same' if not f else 'blocked' if f&~t else 'single' if f.bit_count()==1 else 'extra'
    return f'waiting {u} failed {f} {v}'

def schedules(m,d):
    hist=Counter()
    for w in permutations(range(m+1)):
        _,f=review(d,w)
        hist[f]+=1
    return hist

def batches(k,h):
    # No pair shortcut here. Compare every smaller rollout.
    rows={}
    for t in range(1<<k):
        new=sum(v for f,v in h.items() if f and not f&~t)
        single=sum(h[1<<i] for i in bits(t))
        smaller=[q for q,v in rows.items() if q&t==q and v['extra']]
        extra=new-single
        check(extra>=0 and (extra or not smaller),'monotone excess')
        first=bool(extra and not smaller)
        groups=[q for q in smaller if rows[q]['kind']=='first']
        if first:groups.append(t)
        groups.sort(key=lambda g:(g.bit_count(),g))
        rows[t]=dict(was=h[0],singles=single,extra=extra,now=h[0]+new,candidates=groups,
                     kind=('first' if first else 'contains' if extra else 'additive'))
    return rows

def detail(m,d,t,row):
    result='was {was} singles {singles} extra {extra} now {now} {kind}'.format(**row)
    if row['candidates']:
        a=row['candidates'][0]
        u=0
        for i in bits(a):u|=d[i]
        w=order_for(m,u)
        check(review(d,w)==(u,a) and a&t==a,'bad batch witness')
        result+=f' {a} waiting {u} order {names(w)}'
    return result

def listing(r):return ' '.join(map(str,r['candidates'])) or '-'
def tables(tools):
    stats=Counter()
    todo=[]
    def flush():
        test(tools,todo)
        todo.clear()
    for m in range(4):
        for k in range(5):
            for d in product(range(1<<m),repeat=k):
                h=schedules(m,d);ledger=batches(k,h)
                stats['families']+=1;stats['orders']+=sum(h.values())
                for t,row in ledger.items():
                    stats[row['kind']]+=1;stats['batches']+=1
                    todo.append((ask('impact',m,d,t),detail(m,d,t,row)))
                    todo.append((ask('find',m,d,t),listing(row)))
                if len(todo)>4000:flush()
    if todo:flush()
    print('PASS literal families',dict(stats),flush=True)

def previous(tools,old):
    examples=[(5,[19,12,22,24]),(5,[14,17,22,24]),(3,[3,5,6]),
              (4,[3,12]),(3,[1,1,5]),(3,[0,5]),(0,[])]
    counts=Counter()
    for m,rows in examples:
        reply=call(old,[ask('all',m,rows)])[0]
        base=int(reply.split()[3])
        items=[s.split(',')[0].split(':') for s in reply.split('|')[1].split()]
        d=[int(s) for s,_ in items]
        prices=[int(v) for _,v in items]
        h=schedules(m,d)
        check(h[0]==base and all(h[1<<i]==v for i,v in enumerate(prices)),'single edits')
        batch=batches(len(d),h)
        todo=[]
        for t,row in batch.items():
            counts['batches']+=1
            todo.extend([(ask('impact',m,d,t),detail(m,d,t,row)),(ask('find',m,d,t),listing(row))])
            for w in permutations(range(m+1)):
                todo.append((ask('order',m,d,t,names(w)),step(d,t,w)))
                counts['edited orders']+=1
            if len(todo)>3200:
                test(tools,todo);todo=[]
        if todo:test(tools,todo)
        print('PASS previous',rows,'rules',d,detail(m,d,t,row))
        counts['lines']+=len(d)
    print('PASS seven sheets',dict(counts),flush=True)

def extremes(tools):
    todo=[]
    for m in range(2,18):
        all_bits=(1<<m)-1
        d=[all_bits^(1<<j) for j in range(m)]
        unit=factorial(m-1);extra=factorial(m)
        old=factorial(m+1)-2*extra
        for j in range(m+1):
            t=(1<<j)-1
            row=dict(was=old,singles=j*unit,extra=extra if m==j else 0,
                     now=old+j*unit+(extra if m==j else 0),
                     candidates=[t] if m==j else [],kind='first' if m==j else 'additive')
            todo.extend([(ask('impact',m,d,t),detail(m,d,t,row)),(ask('find',m,d,t),listing(row))])
    print('17 rivals',todo[-2][1])
    big=(1<<63)-1
    d=[1]*63
    todo.append((ask('impact',1,d,big),f'was 1 singles 0 extra 1 now 2 first {big} waiting 1 order 1,2'))
    todo.append((ask('find',1,d,big),str(big)))
    todo.append((ask('impact',1,d,big-1),'was 1 singles 0 extra 0 now 1 additive'))
    test(tools,todo)
    print('PASS',len(todo),'formula and word-boundary controls per build',flush=True)

def rejects(tools):
    bad=['','impact','impact 5','item 4 0','impact 18 0','impact 017 0','impact -1 0','impact 1 1',
         'find 1 2 1','find 1 01 1','impact 1 1 2','impact 0 1 1','impact 2 0 '+('1 '*64),
         'find 2 18446744073709551616 1','impact 1 1 ０','impact 1 1 1'+' '*4096,
         'order 0 0','order 1 0 1,1','order 1 1 1 1','order 1 1 02,1 1',
         'order 3 0 2,3,0,1','order 3 0 1,2,5,4','order 1 2 2,1 1','find 1 0 NaN']
    test(tools,[(q,'invalid') for q in bad])
    print('PASS',len(bad),'invalid requests rejected per build',flush=True)

if __name__=='__main__':
    with TemporaryDirectory() as td:
        p=Path(td);tools=[build(p,i) for i in (0,3)]
        old=build(p,3,'edits')
        rejects(tools)
        extremes(tools)
        previous(tools,old)
        tables(tools)
