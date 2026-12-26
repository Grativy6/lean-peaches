"""Check every attainable cost for small redacted grids and a sharp family."""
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

def tools(d):
    return tuple([build(d,k,name) for k in [0,3]] for name in ['branches','invoice'])


def public_request(x):
    k,words=parse(x)
    check(k<=16 and len(words)>0,'Use at most sixteen visible lines and at least one quote')
    return k,[s if k else '' for s in words]

def complete(visible,bits):
    t,v=public_request(visible)
    check(len(bits)==len(v) and set(bits)<=set('01'),'hidden scenario flags')
    return ' '.join([str(t+1)]+[b+w for b,w in zip(bits,v,strict=True)])

def read_report(msg):
    tag,high,*pairs=msg.split()
    check(tag in ('open','conflict'),'invalid reported status')
    cases=[s.split(':') for s in pairs]
    check([int(a) for a,b in cases]==list(range(int(high),0,-1)),'missing price')
    return tag,int(high),[(int(a),b) for a,b in cases]

def claims(reply,request):
    tag,limit,forms=read_report(reply)
    t,words=public_request(request)
    check((tag=='open')==any('1' not in w for w in words),'visible match')
    check(forms[0][1]==''.join(str(int('1' not in w)) for w in words),'peak flags')
    check(1<=limit<=min(len(words),t+1),'bounds')
    return forms

def small(exes):
    n=work=0
    freq=Counter()
    for m in range(1,5):
        for t in range(4):
            calls=[encode(t,row) for row in product(range(1<<t),repeat=m)]
            n+=len(calls)
            x,y=(call(ex,calls) for ex in exes)
            check(x==y,'different builds')
            for src,msg in zip(calls,x,strict=True):
                forms=claims(msg,src)
                seen={}
                for word in product('01',repeat=m):
                    bits=''.join(word)
                    out=investigate(*parse(complete(src,bits))).split()
                    seen[bits]=None if out[0]=='match' else int(out[1])
                    work+=1
                predicted={a for a,b in forms}
                if msg.startswith('open'):predicted.add(None)
                check(set(seen.values())==predicted,'wrong interval')
                for cost,bits in forms:check(seen[bits]==cost,'witness failed')
                freq[forms[0][0]]+=1
                for bits,v in seen.items():
                    for j in range(m):
                        other=seen[bits[:j]+'1'+bits[j+1:]]
                        if v is not None:check(v-1<=other<=v,'one new mismatch')
    print('PASS',n,'fixed visible grids,',work,'full completions. Maxima and frequency',sorted(freq.items()),flush=True)

def stress(exes):
    messages=[]
    for t in range(1,17):
        messages.append(encode(t,[1<<k for k in range(t)]))
        messages.append(encode(t,[1<<k for k in range(t)]+[0]))
    messages.extend([encode(0,[0]*64),encode(16,[65535]*64)])
    x,y=(call(ex,messages) for ex in exes)
    check(x==y,'stress agreement')
    for q,r in zip(messages,x,strict=True):
        t,words=public_request(q)
        forms=claims(r,q)
        if len(words)<64:
            check(len(forms)==len(words),'fan')
            for size,b in forms:
                # Individual visible items exclude only their corresponding quote.
                # The hidden item can eliminate exactly the marked quotes.
                check(size==b.count('0')+int('1' in b),'family completion')
        else:check(len(forms)==1,'single recurring price')
    print('PASS',len(messages),'larger grids including 16 visible lines, 17 possible prices and 64 quotes.')
    bad=['','0','0 0','0 - x','1','17 '+'0'*17,'-1 0','1 '+'1 '*65,
         '2 -','2 1?','2 10 -','01 1','１ 1','2 １0','3 0000']
    for exe in exes:check(call(exe,bad)==['invalid']*len(bad),'invalid control')
    print('PASS',len(bad),'malformed messages rejected per build.')
    for q,r in zip(messages[30:32],x[30:32]):print(q[:45],'=>',r)

if __name__=='__main__':
    with TemporaryDirectory() as td:
        exes=[build(Path(td),opt,'veil') for opt in (0,3)]
        small(exes)
        tests=['3 100 010 001 000','3 100 010 001','0 - - -']
        for z,r in zip(tests,call(exes[0],tests)):print(z,'=>',r)
        stress(exes)
