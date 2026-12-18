"""Natural midpoint, dodecahedron sign rank seven. Requires g++, Python and NumPy."""
from pathlib import Path
import subprocess,sys,os,tempfile,math,concurrent.futures
import options as o
import numpy as np

P=[10009,10039,10061,10069,10079,10091,10099,10111,10139,10141,10151,10159,10169,10181,10211,10259,10271,10289,10301,10321,10331,10369,10391,10399]
def inputs(path):
    with path.open('w') as out:
        for j,(ind,_) in enumerate(o.R7):
            perms=[p for p in o.syms if set(p[ind])==set(ind)]
            ids=np.array([[ind.index(i) for i in p[ind]] for p in perms])
            W=o.w[ind]
            pivot=o.piv(W)
            assert len(pivot)==7
            print(j,len(ind),len(ids),*ids.ravel(),*W[:,pivot].ravel(),*o.D[pivot].ravel(),file=out)
def replay(tmp,jobs):
    inp=tmp/'rank7.in'
    inputs(inp)
    root=Path(__file__).resolve().parent
    assert len(set(P))==24 and math.prod(P)>1000000**14
    assert all(10000<p<11000 and p%5 in (1,4) and all(p%k for k in range(2,math.isqrt(p)+1)) for p in P)
    for name in ['rows','angles','radii']:
        subprocess.run([os.environ.get('CXX','g++'),'-O3','-march=native','-fopenmp','-std=c++17',name+'.cpp','-o',tmp/name],cwd=root,check=True)
    def solve(p):
        folder=tmp/str(p)
        folder.mkdir()
        prev=inp
        numbers=[]
        for name,extras in [('rows',[]),('angles',[inp]),('radii',[inp,'3','0','7'])]:
            dst=folder/name
            with prev.open('rb') as ins,dst.open('xb') as outs:
                result=subprocess.run([tmp/name,*extras,str(p)],stdin=ins,stdout=outs,
                        stderr=subprocess.PIPE,check=True,env=dict(os.environ,OMP_NUM_THREADS='1'))
            assert len(result.stderr.splitlines())==dict(rows=6,angles=3,radii=8)[name]
            if name=='radii':assert sum(int(row.split()[1]) for row in result.stderr.splitlines())==numbers[-1]
            numbers.append(sum(1 for _ in dst.open('rb')))
            if prev!=inp:prev.unlink()
            prev=dst
        assert numbers[0]>0 and numbers[1]>0 and numbers[2]==0
        return p,numbers
    with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as pool:
        for p,numbers in pool.map(solve,P):
            print('Prime',p,'after lengths, K tests, joint radius tests:',*numbers,flush=True)
    print('All rank-seven checks passed.')
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Use assertions')
    with tempfile.TemporaryDirectory(prefix='rank-seven-') as path:
        replay(Path(path), min(8,max(1,int(sys.argv[1]) if len(sys.argv)>1 else 4)))
