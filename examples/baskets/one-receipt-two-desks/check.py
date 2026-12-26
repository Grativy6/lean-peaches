"""Enumerate policies on small receipt sets by their operational obligation."""
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
from verify import ROOT,digest,require

HIST=[[1],[1,1],[1,4,1],[1,18,18,1],[1,166,656,166,1],[1,7579,189967,189967,7579,1]]


def exhaustive(n):
    domain=range(2**n)
    subsets=[[t for t in domain if t|s==s] for s in domain]
    limits=[]
    for s in domain:
        for x in subsets[s]:
            for y in subsets[s]:
                limits.append((x,y,s.bit_count()))
    seen=0
    hist=[0]*(n+1)
    for a in product(*(range(1+v.bit_count()) for v in domain)):
        seen+=1
        b=[s.bit_count()-a[s] for s in domain]
        ok=all(a[x]+b[y]<=cap for x,y,cap in limits)
        mono=all(a[t]<=a[s] and b[t]<=b[s] for s in domain for t in subsets[s])
        require(ok==mono,'criterion')
        if not ok:continue
        hist[a[-1]]+=1
        for x,y in product(domain,repeat=2):
            require((x&y).bit_count()<=a[x]+b[y]<=(x|y).bit_count(),'bound')
    require(hist==HIST[n],'histogram')
    print(n,'receipts, complete-state policies',seen,'safe under disagreement',sum(hist),'actual cases tested per policy',len(limits))


def row(n,kind,parameter,x,y,repeat=False):
    def selection(v):
        return {i for i in range(n) if v&(1<<i)}
    X,Y=selection(x),selection(y)
    fields=[f'{letter}:{i}' for letter,items in [('A',X),('B',Y)] for i in sorted(items)]
    if repeat:fields+=fields[::-1]
    def left(s):
        if kind=='owner':return len(s&selection(parameter))
        if kind=='reserve':return min(parameter,len(s))
        if kind=='bad':return int(len(s)==1)
        raise ValueError(kind)
    vals=left(X),len(Y)-left(Y),len(X&Y),len(X|Y)
    return ' '.join([f'view {n} {kind} {parameter}',*fields]),vals


def query(n):
    m=2**n
    for x,y in product(range(m),repeat=2):
        for kind,parameter in [('owner',mask) for mask in range(m)]+[('reserve',k) for k in range(n+1)]+[('bad',0)]:
            yield n,kind,parameter,x,y


def native(xs,sizes):
    src=ROOT/'rust/desks.rs'
    print(subprocess.check_output(['rustc','--version'],text=True).strip(),digest(src))
    commands=['count '+str(n) for n in sizes]
    expected=[','.join(map(str,HIST[n])) for n in sizes]
    for args in xs:
        for repeat in (False,True):
            q,vals=row(*args,repeat)
            commands.append(q)
            expected.append(' '.join(map(str,vals)))
    bad=['count 6','count 5 x','view 2 owner 4','view 1 reserve 1 C:0','view 0 bad 0 B:0','view 3 owner 1 A:3','view 3 bad 0 A:','']
    commands+=bad
    expected+=['invalid']*len(bad)
    with TemporaryDirectory() as td:
        exe=Path(td)/'reader'
        for level in [0,3]:
            subprocess.run(['rustc','-Dwarnings','--edition=2021','-C',f'opt-level={level}',
                            str(src),'-o',str(exe)],check=True,timeout=40)
            p=subprocess.run([exe],input='\n'.join(commands)+'\n',capture_output=True,text=True,
                             timeout=65,check=True)
            require(not p.stderr and p.stdout.splitlines()==expected,'output mismatch')
            print('PASS Rust opt-level',level,len(commands),'queries, including duplicate delivery and invalid input')
    for n in sizes:print('n',n,'safe assignment histogram by final A',HIST[n],'total',sum(HIST[n]))


if __name__=='__main__':
    for n in range(4):exhaustive(n)
    tests=[q for n in range(5) for q in query(n)]
    tests.extend([(17,'reserve',8,65535,131071),(17,'owner',1234,3456,120000)])
    native(tests,range(6))
    require(row(2,'bad',0,1,3)[1]==(1,2,1,2),'over-release')
    print('CONTROL A sees one, B sees two. A receives one, B two, with only two retired.')
    print('The 4- and 5-receipt policy censuses use a Rust enumeration of incremental assignments, not a theorem about their counts.')
