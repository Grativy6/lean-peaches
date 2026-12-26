"""Check literal separation costs and all target projections."""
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


from survey import partitions,prices
def msg(t,rows,tags,keep=None):
    choice=('best' if keep is None else ','.join(str(i+1) for i in keep) or '-')
    data=[str(g+1)+':'+(''.join(str(row>>k&1) for k in range(t)) or '-') for g,row in zip(tags,rows,strict=True)]
    return ' '.join([str(t),choice]+data)


def read_case(s):
    fields=s.split()
    def number(x,lo,hi):
        check(re.fullmatch('0|[1-9][0-9]?',x) and lo<=int(x)<=hi,'index or size')
        return int(x)
    check(2<=len(fields)<=66,'need size and requested copy')
    t=number(fields[0],0,16)
    groups=[]
    words=[]
    for token in fields[2:]:
        a,sep,b=token.partition(':')
        check(sep and ((not t and b=='-') or (t and len(b)==t and set(b)<=set('01'))),'invalid quote word')
        groups.append(number(a,1,64)-1)
        words.append(b)
    request=fields[1]
    proposed=([] if request=='-' else
             [number(x,1,len(groups))-1 for x in request.split(',')])
    check(len(proposed)==len(set(proposed)),'repeated slot')
    matrix=[sum(1<<k for k,b in enumerate(word) if b=='1') for word in words]
    return t,matrix,groups,proposed


def project(t,rows,g,selection,i):
    return encode(t+1,[(rows[j]&~rows[i]) | (int(g[i]!=g[j])<<t) for j in selection])

def costs(s,answer):
    t,rows,g,selection=read_case(s)
    head,prices_str=answer.split('|')
    labels=prices_str.split()
    check(len(labels)==len(rows),'all originals')
    found=None
    for i,quote in enumerate(labels):
        if quote.startswith('by'):
            j=int(quote[2:])-1
            check(j in selection and g[i]==g[j] and rows[j]&~rows[i]==0,'bad standby')
        else:
            k,mask=map(int,quote.split(':'))
            check(mask.bit_count()==k and mask<2**(t+1) and k<=len(selection),'budget')
            check(rows[i]&mask==0,'no original witness')
            # One hypothetical hidden assignment, plus only the returned lines.
            compatible=[not (q&mask) and (mask<2**t or g[j]==g[i]) for j,q in enumerate(rows)]
            check(compatible[i] and not any(compatible[j] for j in selection),'not a distinguishing view')
            if found is None or k<found[0]:found=(k,i+1,mask)
    check(head.strip()==('stable' if found is None else 'loss '+' '.join(map(str,found))),'answer')
    return found

def run_small(audits):
    hist=Counter()
    for m in range(5):
        for t in range(3):
            for g in partitions(m):
                for h in (1,2) if t*m<=5 else (1,):
                    queries=[]
                    expected=[]
                    for rows in product(range(1<<t),repeat=m):
                        actual=prices(t,h,rows,g)
                        for mask,cost in enumerate(actual):
                            queries.append(msg(t,rows,g,[i for i in range(m) if mask>>i&1]))
                            expected.append(cost)
                    left,right=(call(exe,queries) for exe in audits)
                    check(left==right,'compile profile')
                    for i,answer in enumerate(left):
                        witness=costs(queries[i],answer)
                        k=None if witness is None else witness[0]
                        check(k==expected[i],(queries[i],answer,k,expected[i]))
                        hist[k]+=1
    check(sum(hist.values())==73250,'inventory')
    print('PASS',sum(hist.values()),'proposed copies, every ordinary completion and selection.',dict(hist),flush=True)

def sharp(t,r,k):
    q=k-1
    check(q<=t and q<r,'range')
    return msg(t,[1<<i if i<q else 0 for i in range(r+1)],
               [0 if i<q or i==r else 1 for i in range(r+1)],list(range(r)))

def run_more(audits):
    work=[]
    for t in range(17):
        for r in range(1,t+2):
            for k in range(1,r+1):work.append((sharp(t,r,k),k))
    work+=[(sharp(16,63,k),k) for k in [1,2,5,16,17]]
    questions=[q for q,k in work]
    a,b=(call(exe,questions) for exe in audits)
    check(a==b,'stress builds')
    for (request,k),reply in zip(work,a,strict=True):
        found=costs(request,reply)
        check(found[0]==k and found[2]>>read_case(request)[0]==1,'sharpness')
    print('PASS',len(work),'sharp examples at every possible positive threshold to 17.')
    bad=['','2','1 0','1 1,1 1:1','01 -','0 - 1:0','3 - 0:000','2 best 1:00',
         '17 1 1:'+'1'*17,'1 1 01:0','1 - 1:０','1 - 65:1','2 2 1:01','0 - '+'1:- '*65]
    for exe in audits:check(call(exe,bad)==['invalid']*len(bad),'bad input')
    print('PASS',len(bad),'invalid formats per build.')
    for x in ['2 1,2,3 1:10 1:01 2:00 1:00','2 1,2,3 1:10 1:01 1:00 1:00',
              '2 1,2 1:10 1:01 2:00 1:00',sharp(16,17,17)]:
        print(x[:70],'=>',call(audits[0],[x])[0])
if __name__=='__main__':
    with TemporaryDirectory() as td:
        programs=[build(Path(td),k,'audit') for k in (0,3)]
        run_small(programs)
        run_more(programs)
