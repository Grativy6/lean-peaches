"""Compare Rust results to a size-ordered combination reader."""
from itertools import product,islice
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory
from hashlib import sha256
import subprocess


def check(ok,msg):
    if not ok:raise ValueError(msg)

def build(d,opt):
    src=Path(__file__).resolve().parent/'rust/invoice.rs'
    exe=d/f'reader{opt}'
    subprocess.run(['rustc','-Dwarnings','--edition=2021','-C',f'opt-level={opt}',src,
                    '-o',exe],check=True,timeout=45)
    print('invoice.rs',sha256(src.read_bytes()).hexdigest(),'opt',opt,flush=True)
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

def test(exes,cases):
    it=iter(cases)
    count=0
    hist=Counter()
    while chunk:=list(islice(it,2048)):
        expected=[investigate(*parse(s)) for s in chunk]
        for exe in exes:
            results=call(exe,chunk)
            if results!=expected:
                i=next(k for k,v in enumerate(results) if v!=expected[k])
                raise ValueError((chunk[i],results[i],expected[i]))
        count+=len(chunk)
        for s in expected:
            parts=s.split()
            hist['match' if parts[0]=='match' else 'reject-on-'+parts[1]]+=1
    print('PASS',count,'matrices per build',dict(sorted(hist.items())),flush=True)
    return count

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

if __name__=='__main__':
    with TemporaryDirectory() as d:
        exes=[build(Path(d),k) for k in [0,3]]
        check(test(exes,inputs())==74963,'tiny survey')
        check(test(exes,challenge())==91,'stress inventory')
        bad=['','18','0 0','3 100 00','1 1 0 7','4 0000 x','0 --','１ 0','01 0',
             '1 '+'1 '*65,'+1 0','1 ０','-1','1 -','4 1111 010-']
        for exe in exes:
            check(call(exe,bad)==['invalid']*len(bad),'invalid syntax')
        print('PASS',len(bad),'invalid messages per build')
        data=['4 1000 0100 0010','3 110 101','3 110 101 011','4 1000 0000 0010','0','0 -',encode(17,[1<<i for i in range(17)])]
        for s,r in zip(data,call(exes[0],data),strict=True):print(s,'=>',r)
