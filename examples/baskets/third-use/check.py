"""Quota controls. Small exhaustive histories, refusal preservation and a separate Rust implementation."""
from pathlib import Path
from tempfile import TemporaryDirectory
from itertools import product
from collections import Counter
import os, subprocess

if not __debug__:raise SystemExit('Keep checks enabled')
ROOT=Path(__file__).resolve().parent

def oracle(seq,n=17):
    used=[0]*n
    out=''
    for i in seq:
        assert 0<=i<n
        if used[i] < 2:
            out+=str(used[i])
            used[i]+=1
        else:
            out+='X'
    return out, sum(c*3**i for i,c in enumerate(used)), sum(2**i for i,c in enumerate(used) if c==1), sum(2**i for i,c in enumerate(used) if c==2)


def finite():
    tested=0
    for n in range(8):
        for cap in range(5):
            # A transcript of future permit/refuse answers distinguishes all counts.
            signatures=set()
            for amounts in product(range(cap+1),repeat=n):
                signature=tuple(tuple(t+x<cap for t in range(cap)) for x in amounts)
                assert signature not in signatures
                signatures.add(signature)
                assert tuple(cap-sum(row) for row in signature)==amounts
            assert len(signatures)==(cap+1)**n
            tested+=len(signatures)
        fibers=Counter()
        answers=set()
        for amounts in product(range(3),repeat=n):
            old=tuple(x%2 for x in amounts)
            can=tuple(x<2 for x in amounts)
            assert (old,can) not in answers
            answers.add((old,can))
            fibers[old]+=1
        assert max(fibers.values())==2**n==fibers[(0,)*n]
    print('PASS',tested,'count vectors. Caps 0 to 4 and sizes 0 to 7, including all parity fibers at cap two.')
    print('17 terms at cap 2:',3**17,'states,',(3**17-1).bit_length(),'bits. Zero legacy word hides',2**17,'different eligibility vectors.')


def native(words):
    with TemporaryDirectory() as td:
        path=Path(td)/('desk.exe' if os.name=='nt' else 'desk')
        src=ROOT/'rust/desk.rs'
        inp=''.join(' '.join(map(str,xs))+'\n' for xs in words)
        expected=[' '.join(map(str,oracle(xs))) for xs in words]
        for opt in [[],['-O']]:
            subprocess.run(['rustc','-Dwarnings','--edition=2021',*opt,str(src),'-o',str(path)],check=True,timeout=90)
            p=subprocess.run([str(path)],input=inp,check=True,capture_output=True,text=True,timeout=90)
            if not opt:print(p.stderr.strip())
            assert p.stdout.splitlines()==expected
            print('PASS',len(words),'attempt tapes,',('optimized' if opt else 'debug'), 'both counters, response bits and final state.')


if __name__=='__main__':
    finite()
    tests=[x for n in range(1,10) for x in product(range(3),repeat=n)]
    tests+= [tuple(range(17))*3,tuple(reversed(range(17)))*3]
    tests+= [(i,j,i,i,j,j) for i in range(17) for j in range(17) if i>=3 or j>=3]
    native(tests)
