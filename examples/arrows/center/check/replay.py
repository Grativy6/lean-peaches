"""Finite exclusion for eight equal arrows, using Python 3.11+ / NumPy / GNU g++.
Run python3 -B replay.py --jobs 4 from this folder. No downloads or writes
to the inputs. Each part can also be replayed on its own.
"""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
from tempfile import TemporaryDirectory
from itertools import combinations, permutations, product
from math import prod, isqrt
import argparse, os, subprocess, sys, time
import numpy as np
import options as op
import systems as sy
from columns import dot,neg,diff,half
import eliminate

HERE=Path(__file__).resolve().parent
PRIMES=[10009,10039,10061,10069,10079,10091,10099,10111,10139,10141,10151,10159,10169,10181,10211,10259,10271,10289,10301,10321,10331,10369,10391,10399]

def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))

def controls():
    assert len(set(PRIMES))==24
    assert all(prime(p) and 10000<p<11000 and p%5 in (1,4) for p in PRIMES)
    assert prod(PRIMES)>500000**16 and prod(PRIMES[:12])>500000**8
    assert prime(32749) and prime(1013) and prime(1009)
    assert all((i*i-i-1)%1013 for i in range(1013))
    # The geometric incidence descriptions used by the off-center check.
    lines=half+[neg(p) for p in half]
    stars=set()
    for q in combinations(range(10),4):
        for signs in product((0,10),repeat=3):
            Q=(q[0],)+tuple(t+z for t,z in zip(q[1:],signs))
            if not any(map(sum,zip(*(lines[i] for i in Q)))):
                stars.add(q)
    assert len(stars)==5
    for a,b in combinations(stars,2):assert len(set(a)&set(b))==1
    # Flags: a signed shared line and an ordered pair of stars through it.
    # Fix the first star's three other lines in any order up to one swap.
    seen=set()
    for p in op.sx:
        for j,k in [(1,2),(2,1)]:
            seen.add((p[0],p[j]%10,p[k]%10,p[3]%10,frozenset(p[i]%10 for i in (4,6,8))))
    required=set()
    for first,second in permutations(stars,2):
        a,=set(first)&set(second)
        for b,c,d in permutations(set(first)-{a}):
            for e in [a,a+10]:required.add((e,b,c,d,frozenset(set(second)-{a})))
    assert seen==required and len(seen)==240
    a,b,c,e,f,x=[lines[j] for j in [0,11,12,14,16,5]]
    g=lines[18]
    assert not any(map(sum,zip(a,b,c,lines[3])))
    assert not any(map(sum,zip(a,e,f,g)))
    assert diff(x,diff(g,b))==lines[7] and diff(x,diff(c,f))==lines[9]
    assert len(op.piv(np.array([a,b,c,e,f,x])))==6
    # With just six signed columns the 494 bases cannot contain an octahedron.
    n=0
    for ix in combinations(op.forms,6):
        M=sy.param(op.w[list(ix)],6)
        if M is None:continue
        n+=1
        blocks={}
        for signs in product((1,-1),repeat=5):
            v=tuple(map(int,np.array((1,)+signs)@M))
            blocks.setdefault(dot(v,v),[]).append(v)
        for B in blocks.values():
            for i,u in enumerate(B):
                partners=[v for v in B[i+1:] if dot(u,v)==(0,0)]
                assert not any(dot(v,w)==(0,0) for v,w in combinations(partners,2))
    assert n==494
    print('240 flags, five stars and 494 six-column controls passed.',flush=True)


def run(c,root,subset,jobs):
    env=dict(os.environ,OMP_NUM_THREADS=str(jobs),OPENBLAS_NUM_THREADS='1')
    def exe(*cmd,src=None,dst=None,err=None):
        with (root/src).open('rb') if src else open(os.devnull,'rb') as inp:
            with (root/dst).open('wb') if dst else open(os.devnull,'wb') as out:
                p=subprocess.run(cmd,input=None,stdin=inp,stdout=out if dst else None,stderr=subprocess.PIPE,
                                 cwd=HERE,env=env)
        if p.returncode:
            print(p.stderr.decode(errors='replace')[-1250:])
            p.check_returncode()
        if err:
            (root/err).write_bytes(p.stderr)
        return p.stderr.decode()
    def build(name):
        exe(c,'-std=c++17','-O3','-march=native','-fopenmp','-ftrapv' if name in ('fixed','offexact') else '-fno-strict-overflow',
            name+'.cpp','-o',root/name)
    def batch(name,src,primes):
        def one(p):
            path=name+'-'+str(p)
            msg=exe(root/name,str(p),src=src,dst=path)
            if name=='thin':
                assert int(msg.strip())==numrows
            return (root/path).read_text().splitlines()
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            return list(pool.map(one,primes))

    print('Replay',subset,flush=True)
    if subset in ['planes','lines']:op.save(root)
    if subset=='planes':
        build('sieve');build('fixed')
        msg=exe(root/'sieve',src='global.in',dst='hits')
        assert len(msg.splitlines())==84
        print('Central rank eight. Number of sign selections before pruning:',
              sum(__import__('math').comb(len(a),8) for a,_ in op.reps))
        msg=exe(root/'fixed',root/'global.in',src='hits',dst='wins')
        print(msg.strip())
        assert not (root/'wins').stat().st_size
        assert '327034' in msg and '1830' in msg
    elif subset=='lines':
        build('reduced');build('motion7');build('thin')
        exe(root/'motion7',src='full7.in',dst='glob7.tmp')
        exe(root/'reduced',src='full7.in',dst='full.tmp')
        exe(root/'reduced','sparse',src='color7.in',dst='sparse.tmp')
        for f,expected in [('glob7.tmp',90650),('full.tmp',13784),('sparse.tmp',14148)]:
            assert len((root/f).read_text().splitlines())==expected
        sy.pack(root)
        numrows=len((root/'lists.in').read_text().splitlines())
        assert numrows>=41915
        tests=batch('thin','lists.in',PRIMES[:12])
        print('One-vector tests at twelve primes:',list(map(len,tests)))
        assert not any(tests)
    elif subset=='motion':
        build('motion')
        mat=list(sy.base6())
        assert len(mat)==315 and max(abs(m).sum(axis=0).max() for m in mat)<=64
        with (root/'free').open('w') as f:
            for j,m in enumerate(mat):print(j,*m.ravel(),file=f)
        results=batch('motion','free',PRIMES)
        print('Two-vector tests at twenty-four primes:',list(map(len,results)))
        union=sorted({tuple(map(int,row.split()[:4])) for lines in results for row in lines})
        assert len(union)==744
        with (root/'residual').open('w') as f:
            for row in union:print(*row,file=f)
        exe(sys.executable,'-B','eliminate.py',root/'free',root/'residual')
    elif subset=='fibers':
        build('offall');build('offexact')
        exe(sys.executable,'-B','fibers.py',root/'midpoints')
        msg=exe(root/'offall',src='midpoints',dst='qualify')
        print(msg.strip(),flush=True)
        assert '6453 inputs' in msg and '150358 matches' in msg
        msg=exe(root/'offexact',root/'midpoints',src='qualify',dst='hits2')
        print(msg.strip())
        assert 'equal 150358' in msg and not (root/'hits2').stat().st_size
    print('PASS',subset,flush=True)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Do not disable assertions')
    parts=['planes','motion','lines','fibers']
    arg=argparse.ArgumentParser(description=__doc__)
    arg.add_argument('--part',choices=parts)
    arg.add_argument('--jobs',type=int,default=4,choices=range(1,9))
    args=arg.parse_args()
    controls()
    for which in ([args.part] if args.part else parts):
        with TemporaryDirectory(prefix='one-center-') as tmp:
            run(os.environ.get('CXX','g++'),Path(tmp),which,args.jobs)
    print('All requested parts passed.')
