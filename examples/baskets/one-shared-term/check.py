"""Compare independent and common-term outcomes by literal enumeration."""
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


from survey import smallest,examples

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


def prices(m,public,hidden):
    full=(1<<m)-1
    free=set()
    tied=set()
    for extra in product(range(full+1),repeat=hidden):
        r=smallest(m,public+extra)
        if all(v in (0,full) for v in extra):tied.add(r)
        free.add(r)
    return free,tied

def vector(m,bits):
    return ''.join(str(bits>>i&1) for i in range(m))

def render_cases(exes,readers):
    requests=[]
    labels=[]
    stats=Counter()
    for m,t,h in examples():
        rows=list(product(range(1<<m),repeat=t))
        rowwords=[str(t)+' '+' '.join(''.join(str(x>>i&1) for x in row) or '-' for i in range(m))
                  for row in rows]
        groups=incoming(rowwords,readers[1])
        qs=[g[-1] for g in groups]
        x,y=(call(b,qs) for b in readers[0][1])
        check(x==y,'cost readers')
        for public,b,g,quote in zip(rows,rowwords,groups,x,strict=True):
            _,z,_,_,q=g
            check(investigate(*parse(q))==quote,'unexpected base price')
            u=int(quote.split()[1])
            free,tied=prices(m,public,h)
            check((None in free)==(None in tied),'existence')
            encode_set=lambda xs:','.join(map(str,sorted(xs-{None})))
            status='open' if None in free else 'conflict'
            v='same' if free==tied else 'different'
            labels.append(f'{status} {encode_set(free)} {encode_set(tied)} {v}')
            requests.append(f'profile {u} {z} {h}')
            stats[v]+=1
    for exe in exes:check(call(exe,requests)==labels,'spectrum mismatch')
    print('PASS',len(requests),'visible tables with specified hidden counts',dict(stats))
    print('At visible price 17 and one missing item',call(exes[0],['profile 17 0 1'])[0])

def validate_blocks(exes):
    total=broken=0
    for m,t,h in examples():
        if not t:continue
        whole=(1<<m)-1
        blocks=list(product(range(1<<m),repeat=h))
        query=['block '+str(m)+' '+' '.join(vector(m,x) for x in extra) for extra in blocks]
        left,right=(call(exe,query) for exe in exes)
        check(left==right,'block readers')
        for extra,reply in zip(blocks,left,strict=True):
            total+=1
            tag,*slots=reply.split()
            for prefix in product(range(whole+1),repeat=t):
                r=smallest(m,prefix+extra)
                if tag=='unchanged':
                    check(r==smallest(m,prefix),'quiet')
                elif tag=='one':
                    check(r==1 and extra[int(slots[0])-1]==whole,'universal')
                else:check(tag=='challenge','unexpected reply')
            if tag=='challenge':
                broken+=1
                slot=int(slots[0])-1
                proposed=sum(int(b)<<i for i,b in enumerate(slots[1]))
                check(0<proposed<whole and proposed^extra[slot]==whole,'missing complementary column')
                prefix=(proposed,)*t
                check(smallest(m,prefix) is None and smallest(m,prefix+extra)==2,'bad example')
    print('PASS',total,'fixed hypothetical blocks and visible widths.',broken,'explicit two-line counterexamples.')

def controls(exes):
    cases=[('block 2 10 11','one 2'),('block 2 11 01','one 1'),('block 2 00 00','unchanged'),
           ('block 3 101','challenge 1 010'),('block 3','unchanged'),('block 64 '+'1'*64,'one 1'),
           ('profile 0 5 1000000','open 1,2,3,4,5 1 different'),('profile 2 0 2','conflict 1,2 1,2 same'),
           ('profile 0 1 200','open 1 1 same'),('profile 0 2 1','open 1 1 same')]
    invalid=['','profile 0 0 2','profile 1 2 0','profile 63 2 1','profile 0 3 -1','profile 0 01 2',
             'block 65','block ０','block 1 00','block 2 11 20','block 2 10 x','block 2 '+'00 '*4097,
             'profile 18446744073709551615 1 1','profile 1 0 1 2','block']
    for exe in exes:
        check(call(exe,[s for s,_ in cases])==[v for _,v in cases],'boundary')
        check(call(exe,invalid)==['invalid']*len(invalid),'syntax')
    print('PASS',len(cases),'boundaries and',len(invalid),'invalid inputs per build.')

if __name__=='__main__':
    with TemporaryDirectory() as temp:
        d=Path(temp)
        tools0=programs(d)
        exes=[build(d,k,'compare') for k in (0,3)]
        render_cases(exes,tools0)
        validate_blocks(exes)
        controls(exes)
