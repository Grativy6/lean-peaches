"""Check public column partitions and all attainable prices on small fillings."""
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


from survey import smallest

def group(request,s):
    t,words=parse(request)
    require=check
    a,z,f,g=s.split()
    a,z=int(a),int(z)
    f=[int(x)-1 for x in f.split(',')]
    g=[int(x)-1 for x in g.split(',')]
    m=len(words)
    require(m>0 and a>=0 and z>=0 and a+z==m,'group sizes')
    require(sorted(f)==sorted(g)==list(range(m)),'not a permutation')
    for i in range(m):
        require(g[f[i]]==i and f[g[i]]==i,'not inverse')
        require(('1' in words[f[i]])==(i<a),'misclassified quote')
    reduced=' '.join([str(t)]+[words[i] for i in f[:a]])
    return a,z,f,g,reduced

def programs(d):
    return tools(d),[build(d,k,'group') for k in (0,3)]

def incoming(inputs,readers):
    a,b=(call(tool,inputs) for tool in readers)
    check(a==b,'two group builds')
    return [group(q,r) for q,r in zip(inputs,a,strict=True)]

def scan(exes):
    (_,read),groupers=exes
    sheets=0
    work=0
    for t in range(4):
        for m in range(1,5):
            source=list(product(range(1<<t),repeat=m))
            inputs=[encode(t,row) for row in source]
            plans=incoming(inputs,groupers)
            sub=[r[-1] for r in plans]
            sizes=[investigate(*parse(r)) for r in sub]
            for exe in read:check(call(exe,sub)==sizes,'disputed core')
            for h in range(1,5):
                if (h+t)*m>16 or h+t>5:continue
                for row,plan,answer in zip(source,plans,sizes,strict=True):
                    _,z,f,g,_=plan
                    u=int(answer.split()[1])
                    price=u+min(z,h)
                    sheets+=1
                    actual=set()
                    for hidden in product(range(1<<h),repeat=m):
                        work+=1
                        value=tuple(r|(x<<t) for r,x in zip(row,hidden,strict=True))
                        actual.add(smallest(t+h,value))
                    guess=set(range(1,1+price))
                    if z:guess.add(None)
                    check(guess==actual,'wrong range')
                    # Construct the extreme hidden columns and leave the supplied order alone.
                    top=[r if r else 1<<(t+min(g[i]-(m-z),h-1)) for i,r in enumerate(row)]
                    check(smallest(t+h,top)==price,'upper witness')
    check((sheets,work)==(6148,395838),'census')
    print('PASS',sheets,'visible grid and omission-count cases,',work,'full sheets, upper witnesses checked.')

def stress(exes):
    (_,read),groupers=exes
    cases=[]
    for t in range(1,18):
        for count in (t,32,64):
            rows=[0 if i%2 else 1<<((i//2)%t) for i in range(count)]
            cases.append(encode(t,rows))
    cases.extend([encode(0,[0]*64),encode(17,[1<<i for i in range(17)])])
    plans=incoming(cases,groupers)
    queries=[p[-1] for p in plans]
    a,b=(call(tool,queries) for tool in read)
    check(a==b,'build costs')
    for case,plan,msg in zip(cases,plans,a,strict=True):
        t,words=parse(case)
        q=len(set(w for w in words if '1' in w))
        check(int(msg.split()[1])==q,'singleton core')
        for h in (1,2,17,64,10**6):
            check(q+min(plan[1],h)<=len(words),'ceiling')
    print('PASS',len(cases),'permutations with 0 to 17 visible items and up to 64 quotes.')
    bad=['','0','1','18 '+'1'*18,'01 1','1 01','2 ?','0 0','1 -','1 '+'0 '*65,'0 - 0','3 101 1']
    for exe in groupers:check(call(exe,bad)==['invalid']*len(bad),'syntax')
    print('PASS',len(bad),'invalid cases per build.')
    examples=['2 10 00 01 00','0 - -','2 11 11']
    for x,y in zip(examples,call(groupers[0],examples),strict=True):print(x,'=>',y)
    for forged in ['2 2 1,3,2,2 1,3,2,4','2 2 1,3,2,4 1,2,3,4','2 2 1,2,3,4 1,2,3,4']:
        try:group(examples[0],forged)
        except ValueError:continue
        raise ValueError('false certificate allowed')
    print('PASS duplicated, incorrect inverse and incorrectly grouped column rejected.')

if __name__=='__main__':
    with TemporaryDirectory() as td:
        exes=programs(Path(td))
        scan(exes)
        stress(exes)
