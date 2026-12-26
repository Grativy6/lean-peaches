"""Classify complete transcripts without memorising presentation labels."""
from collections import defaultdict
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
from verify import require,digest,ROOT


def flags(n,x):
    return ''.join('1' if x & 2**k else '0' for k in reversed(range(n)))


def oracle(n,a,b,k):
    mask=2**n-1
    prefix=mask-(2**(n-k)-1)
    last=str(int((a&b)==0))
    return (flags(n,a)+last,flags(n,a if a&prefix else b&(mask-prefix))+last,last)


def native(rows):
    path=ROOT/'rust/checklists.rs'
    print(subprocess.check_output(['rustc','--version'],text=True).strip(),digest(path))
    bad=['1 1 1','1 0 0 2','18 0 0 5','0 1 0 0','1 1 2 1','3 1 0 -1','0 0 0 0 extra','']
    data='\n'.join([' '.join(map(str,q)) for q in rows]+bad)+'\n'
    expected=[' '.join(oracle(*q)) for q in rows]+['invalid']*len(bad)
    with TemporaryDirectory() as td:
        exe=Path(td)/'checklists'
        for level in [0,3]:
            subprocess.run(['rustc','-Dwarnings','--edition=2021','-C',f'opt-level={level}',
                            str(path),'-o',str(exe)],timeout=45,check=True)
            p=subprocess.run([exe],text=True,input=data,capture_output=True,timeout=55,check=True)
            require(not p.stderr and p.stdout.splitlines()==expected,'mismatch')
            print('PASS Rust opt-level',level,len(expected),'queries, including',len(bad),'invalid')


def study(n,k,alg):
    mask=2**n-1
    cells=defaultdict(list)
    for a,b in product(range(mask+1),repeat=2):
        cells[oracle(n,a,b,k)[alg]].append((a,b))
    positive=0
    for trace,inputs in cells.items():
        aa={x for x,y in inputs}
        bb={y for x,y in inputs}
        require(len(aa)*len(bb)==len(inputs),'nonrectangular transcript')
        if trace[-1]=='1':
            positive+=1
            cover=0
            for x in aa:cover|=x
            require(all(y&cover==0 for y in bb),'bad cut')
            exact=[x for x,y in inputs if (y^x)==mask]
            require(len(exact)==1 and exact[0]==cover,'decode')
    require(positive==2**n,'number of clear paths')
    blank=cells[oracle(n,0,0,k)[alg]]
    counts=len({x for x,y in blank}),len({y for x,y in blank})
    require(counts==((1,2**n) if alg==0 else (2**(n-k),2**k)),'empty fixture')
    require(len(cells)==2**(n+1)-1,'all reachable transcripts')
    return counts


def grid(maximum):
    return [(n,a,b,k) for n in range(maximum+1) for a in range(2**n)
            for b in range(2**n) for k in range(n+1)]


if __name__=='__main__':
    tests=grid(6)
    for n in range(7):
        for k in range(n+1):
            for alg in (0,1):study(n,k,alg)
        print(n,'terms, all',n+1,'opening sizes, both public plans rectangular.',
              2**n,'clean paths each.')
    # The two complement examples have matching verdicts. Recombining them can fail.
    require(oracle(1,0,1,0)[2]==oracle(1,1,0,0)[2]=='1' and oracle(1,1,1,0)[2]=='0',
            'one-bit summary control')
    print('CONTROL a verdict-only file fails the rectangle test already at n=1.')
    n=17
    seen=[set(),set(),set()]
    for i in range(2**n):
        q=(n,i,(2**n-1)^i,8)
        tests.append(q)
        for group,path in zip(seen,oracle(*q)):group.add(path)
    require(list(map(len,seen))==[131072,131072,1],'complement class')
    for a,b in [(0,0),(1,1),(2**17-1,2**17-1)]:
        tests.extend((n,a,b,k) for k in range(n+1))
    print('PASS complementary lists of length 17, indexed by all 131072 masks. Distinct observations',
          *map(len,seen))
    native(tests)
