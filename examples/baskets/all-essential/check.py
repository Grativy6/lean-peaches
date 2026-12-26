"""Check both Rust order readers against literal match tables and permutations."""
from itertools import combinations,permutations,product
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory
from hashlib import sha256
import subprocess


def check(ok,msg):
    if not ok:raise ValueError(msg)

def build(d,opt,srcname='orders'):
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

def oracle(t,k,words):
    tests=active(t,k,words)
    m=len(words)
    complete=set()
    for s in range(1<<m):
        actual={j for j in range(m) if s>>j&1}
        hits=[live&actual for live in tests.values()]
        if all(hits) and all({j} in hits for j in actual):complete.add(s)
    minimum=min(x.bit_count() for x in complete)
    ceiling=minimum*comb(t,min(t,k))
    check(all(s.bit_count()<=ceiling for s in complete),'factor failure')
    freq=Counter()
    for order in permutations(range(m)):
        final=greedy(tests,order)
        freq[sum(1<<i for i in final)]+=1
        yield encode(t,k,words,order),keep(tests,final)
    check(set(freq)==complete and sum(freq.values())==factorial(m),'terminal sets')
    yield encode(t,k,words),'orders '+' '.join(f'{s}:{freq[s]}' for s in sorted(freq))

def test(progs,items):
    for exe in progs:
        actual=call(exe,[q for q,_ in items])
        for (q,v),got in zip(items,actual,strict=True):check(v==got,(q,v,got))

def sweep(progs):
    count=orders=multi=0
    for t,max_m in enumerate([5,5,4,3]):
        for m in range(max_m+1):
            for k in range(t+2):
                batch=[]
                for words in product([bitword(t,x) for x in range(1<<t)],repeat=m):
                    expected=list(oracle(t,k,words))
                    answers=expected[-1][1].split()[1:]
                    multi+=int(len({int(x.split(':')[0]).bit_count() for x in answers})>1)
                    count+=1;orders+=len(expected)-1
                    batch.extend(expected)
                test(progs,batch)
    print('PASS',count,'indexed tables and caps,',orders,'literal permutations plus exact distributions.',multi,'allow multiple terminal sizes.')

def extras(progs):
    cases=[(4,1,['0011','0101','0110','1001']),
           (4,2,['0000','0011','0101','0110','1001','1010','1100'])]
    for t,k,rows in cases:
        expected=list(oracle(t,k,rows))
        test(progs,expected)
        print('PASS',*expected[-1])
    # One all-matching quote and a specialist for each k-set.
    total=0
    for t in range(18):
        for k in range(t+1):
            if comb(t,k)>159:continue
            cards=[sum(1<<i for i in a) for a in combinations(range(t),k)]
            rows=['0'*t if t else '-']+[bitword(t,((1<<t)-1)^x) for x in cards]
            n=len(rows)
            initial=tuple(range(n))
            expected=[(encode(t,k,rows,initial),'keep '+' '.join(f'{i+2}:{0 if t==k else x}' for i,x in enumerate(cards))),
                      (encode(t,k,rows,initial[1:]+(0,)),'keep 1:0')]
            if n<=10:
                expected.append((encode(t,k,rows),f'orders 1:{factorial(n)-factorial(n-1)} {(1<<n)-2}:{factorial(n-1)}'))
            total+=1
            test(progs,expected)
            if t==17 and k==2:print('PASS 137 quotes with terminal sizes 136 and 1.')
    print('PASS',total,'Pascal families through 17 items within reader limits, both directions.')
    # The largest row bit and quote index must remain usable.
    largest=['0'*17]*160
    test(progs,[(encode(17,17,largest,range(160)),'keep 160:0'),
                (encode(17,17,largest,reversed(range(160))),'keep 1:0'),
                (encode(17,17,largest[:10]),'orders '+' '.join(str(1<<i)+':362880' for i in range(10)))])
    bad=['','run','all 18 2','run 1 2 - 1','all 2 0 0','run 2 1 1,1 10 10','run 1 1 2 0',
         'all 0 1 0','all 01 1 0','all 2 1 11 1x','all 1 003 0','all 1 18 0',
         'all 1 0 '+'0 '*11,'run 1 1 - '+'0 '*161,'run 1 0 1, 1','all 1 0 １']
    test(progs,[(v,'invalid') for v in bad])
    print('PASS largest input checks and',len(bad),'rejections per build.')

if __name__=='__main__':
    with TemporaryDirectory() as td:
        progs=[build(Path(td),opt) for opt in (0,3)]
        sweep(progs)
        extras(progs)
