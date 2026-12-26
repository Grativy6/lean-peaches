"""Measure the possible lists in each observed class of the previous Rust transcript simulator."""
from pathlib import Path
from itertools import product
from collections import defaultdict
from tempfile import TemporaryDirectory
import subprocess
from verify import ROOT,require,digest

SOURCE=ROOT/'rust/checklists.rs'
EXPECTED='854cfb91cfc2c9c824518684e7f7f2c0e67ddd0f403a8a7909db79cd7fa74469'


def width(r):
    return max(r-1,0).bit_length()


def oracle(n,a,b,k):
    supplier=f'{a:0{n}b}' if n else ''
    buyer=f'{b:0{n}b}' if n else ''
    block=supplier[:k]
    sent=supplier if '1' in block else block+buyer[k:]
    decision='0' if any(x=='1' and y=='1' for x,y in zip(supplier,buyer)) else '1'
    return sent+decision


def batch(n,k):
    return [(n,a,b,k) for a,b in product(range(2**n),repeat=2)]


def native(rows):
    require(digest(SOURCE)==EXPECTED,'reader drift')
    print(subprocess.check_output(['rustc','--version'],text=True).strip(),digest(SOURCE))
    expected=[oracle(*q) for q in rows]
    data=''.join(f'{n} {a} {b} {k}\n' for n,a,b,k in rows)
    with TemporaryDirectory() as td:
        exe=Path(td)/'split'
        for level in [0,3]:
            subprocess.run(['rustc','-Dwarnings','--edition=2021','-C',f'opt-level={level}',
                            str(SOURCE),'-o',str(exe)],check=True,timeout=45)
            r=subprocess.run([exe],text=True,input=data,capture_output=True,check=True,timeout=45)
            received=[s.split()[1] for s in r.stdout.splitlines()]
            require(not r.stderr and received==expected,'transcript difference')
            print('PASS Rust opt-level',level,len(received),'transcripts')
    return received


def measure(rows,outputs):
    clean=defaultdict(list)
    for (n,a,b,k),trace in zip(rows,outputs):
        require(len(trace)==n+1,'depth')
        if trace[-1]=='1':clean[n,k,trace].append((a,b))
    for (n,k,trace),pairs in clean.items():
        A={x for x,y in pairs}
        B={y for x,y in pairs}
        require(len(A)*len(B)==len(pairs),'not rectangular')
        useA=useB=0
        for x in A:useA|=x
        for y in B:useB|=y
        require(useA&useB==0,'shared selected term')
        require(width(len(A))+width(len(B))<=n,'separate budgets')
        if trace=='0'*n+'1':
            require((len(A),len(B))==(2**(n-k),2**k),'extremal trace')
    print('PASS',len(clean),'actual clean transcript classes for n=0..6.')
    for n in range(7):
        for k in range(n+1):
            require(len(clean[n,k,'0'*n+'1'])==2**n,'blank class')


def arithmetic():
    count=0
    for n in range(9):
        for r,s in product(range(1,2**n+2),repeat=2):
            exists=any(r<=2**k and s<=2**(n-k) for k in range(n+1))
            require(exists==(width(r)+width(s)<=n),'split test')
            if r*s<=2**n and not exists:count+=1
    require(3*5<=2**4 and width(3)+width(5)==5,'3 by 5')
    print('CONTROL through n=8, product alone let',count,'ordered impossible targets through (counts by n).')


if __name__=='__main__':
    cases=[q for n in range(7) for k in range(n+1) for q in batch(n,k)]
    measure(cases,native(cases))
    # Query precisely the predicted all-empty class in the 17-term experiment.
    n=17
    k=8
    large=[(n,a,b<<(n-k),k) for a,b in product(range(2**(n-k)),range(2**k))]
    require(set(native(large))=={'0'*n+'1'},'17-term witness')
    print('PASS 512 supplier choices times 256 buyer choices in one 18-bit observation.')
    print('Enumeration covers this rectangle only. The upper bound is mathematical.')
    arithmetic()
