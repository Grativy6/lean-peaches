"""Independently check every branch and compare with direct enumeration."""
from itertools import product,islice
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory
from hashlib import sha256
import subprocess


def check(ok,msg):
    if not ok:raise ValueError(msg)

def build(d,opt,srcname='invoice'):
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

from itertools import combinations
import re

def parse(line):
    fields=line.split()
    check(fields and re.fullmatch('0|[1-9][0-9]?',fields[0]),'Expected a number of lines')
    t=int(fields[0])
    check(t<=17 and len(fields)<=65,'At most 17 lines and 64 quotes')
    words=fields[1:]
    for row in words:
        check((t==0 and row=='-') or (t>0 and len(row)==t and set(row)<=set('01')),
              'Expected one complete binary word per quote')
    return t,words

def encode(t,rows):
    return ' '.join([str(t)]+[''.join(str(row>>j&1) for j in range(t)) or '-' for row in rows])

def investigate(t,words):
    invalid=[{j for j,b in enumerate(s) if b=='1'} for s in words]
    matches=[str(i+1) for i,conflicts in enumerate(invalid) if not conflicts]
    if matches:return 'match '+' '.join(matches)
    for k in range(t+1):
        winners=[]
        for test in combinations(range(t),k):
            if all(not r.isdisjoint(test) for r in invalid):
                winners.append(test)
        if winners:
            def mask(c):return sum(1<<j for j in c)
            x=min(winners,key=mask)
            indices=[]
            for j in x:
                quote=next(i+1 for i,r in enumerate(invalid) if r.isdisjoint(set(x)-{j}))
                indices.append(quote)
            return ' '.join(map(str,['conflict',k,mask(x),len(winners),*indices]))
    raise ValueError('no answer')

def inputs():
    for t in range(5):
        for m in range(5):
            for rows in product(range(1<<t),repeat=m):yield encode(t,rows)

def challenge():
    for n in range(5,18):
        yield encode(n,[1<<j for j in range(n)])
        yield encode(n,[1<<j for j in reversed(range(n))])
        yield encode(n,[1<<(j%n) for j in range(64)])
        yield encode(n,[(1<<n)-1]*64)
        yield encode(n,[3,5,6])
        yield encode(n,[3,5])
        yield encode(n,[0]*64)


def wrong(word,mask):
    return any(mask>>k&1 and b=='1' for k,b in enumerate(word))

def unpack(msg):
    status,*fields=msg.split()
    check(status=='ok','a lower-bound tree was requested')
    steps={}
    for w in fields:
        a,b=w.split(':')
        check(int(a) not in steps,'duplicated step')
        steps[int(a)]=int(b)-1
    return steps

def verify(t,words,k,msg):
    if msg.startswith('refute '):
        v=int(msg[7:])
        check(0<=v<2**t and v.bit_count()<=k and all(wrong(w,v) for w in words),'bad counterexample')
        return 0
    steps=unpack(msg)
    need={0}
    for seen,slot in sorted(steps.items()):
        check(seen in need and 0<=slot<len(words),'foreign step')
        check(not wrong(words[slot],seen),'quote already excluded')
        if seen.bit_count()<k:
            need.update(seen|(1<<j) for j,x in enumerate(words[slot]) if x=='1')
    check(need==set(steps),'missing branch')
    return len(need)

def test(proposers,readers,cases,all_depths):
    hist=Counter()
    n=0
    it=iter(cases)
    while batch:=list(islice(it,1024)):
        top=[investigate(*parse(q)) for q in batch]
        for e in readers:check(call(e,batch)==top,'shortest search')
        req=[]
        targets=[]
        for line,x in zip(batch,top):
            t,w=parse(line)
            size=t+1 if x.startswith('match') else int(x.split()[1])
            for k in (range(t+1) if all_depths else sorted({max(0,min(size-1,t)),min(t,size)})):
                req.append(f'{k} {line}')
                targets.append((t,w,k,size))
        a,b=(call(e,req) for e in proposers)
        check(a==b,'optimization')
        for res,(t,words,k,size) in zip(a,targets,strict=True):
            votes=verify(t,words,k,res)
            check((votes>0)==(k<size),(res,k,size,words))
            hist[votes]+=1
        n+=len(batch)
    print('PASS',n,'matrices.',sum(hist.values()),'budget requests per build. Rejections',
          hist[0],'verified trees',sum(hist.values())-hist[0],'largest reached set',max(hist),flush=True)
    return n,sum(hist.values())

def tools(d):
    return tuple([build(d,k,name) for k in [0,3]] for name in ['branches','invoice'])

def reject(f):
    try:f()
    except ValueError:return
    raise ValueError('bad certificate survived')

if __name__=='__main__':
    with TemporaryDirectory() as td:
        pro,read=tools(Path(td))
        x=test(pro,read,inputs(),True)
        y=test(pro,read,challenge(),False)
        for req in ['0 0','0 0 -','1 3 110 101','1 3 110 101 011','2 4 1000 0100 0010',
                    '3 4 1000 0100 0010','16 '+encode(17,[1<<k for k in range(17)])]:
            print(req[:42],'=>',call(pro[0],[req])[0])
        bad=['','1','0 0 x','0 0 0','-1 3 000','4 3 000','01 3 010','0 3 10','0 2 0x',
             '1 18','1 1 '+'1 '*65,'1 1 0 1 Z','１ 1 0','0 01 1']
        for e in pro:check(call(e,bad)==['invalid']*len(bad),'input acceptance')
        for msg in ['ok 0:1 1:2','ok 0:1 1:2 2:1','ok 0:1 1:2 2:3 2:3','refute 1']:
            reject(lambda:verify(3,['110','101','011'],1,msg))
        print('PASS',x[1]+y[1],'budget requests per build,',len(bad),'rejected inputs and four false receipts.')
