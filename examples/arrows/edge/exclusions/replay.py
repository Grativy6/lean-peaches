"""Recheck the two restricted exclusions, not a universal exclusion of nine."""
from pathlib import Path
from math import isqrt,prod
import subprocess,sys,os,concurrent.futures,tempfile
import folded,options,plane
here=Path(__file__).resolve().parent
primes=[10009,10039,10061,10069,10079,10091,10099,10111,10139,10141,10151,10159,10169,10181,10211,10259,10271,10289,10301,10321,10331,10369,10391,10399]
def run(work,jobs):
    assert all(all(p%k for k in range(2,isqrt(p)+1)) and p%5 in (1,4) for p in primes+[1009])
    assert len(set(primes))==24 and prod(primes)>10000**22
    env=dict(os.environ,OMP_NUM_THREADS=str(jobs))
    def build(n):
        subprocess.run([os.environ.get("CXX","g++"),"-O3","-fopenmp","-march=native","-std=c++17",
                        n+".cpp","-o",work/n],check=True,cwd=here,env=env)
    build("shells")
    path=work/"mat.in"
    with path.open("w") as f:
        for j in range(len(options.reps)-1,-1,-1):
            options.write(f,j,options.w[options.reps[j][0]])
    raw=work/"apertures"
    with raw.open("xb") as out,path.open("rb") as inp:
        r=subprocess.run([work/"shells"],stdin=inp,stdout=out,stderr=-1,env=env,check=True)
    totals=list(map(sum,zip(*(list(map(int,s.split()))[2:] for s in r.stderr.decode().splitlines()))))
    print("Rank eight: invertible, determinant, radii and angle screens",totals)
    assert totals==[8068491550,169724253,114122,15420]
    plane.check(raw)
    print("Rank eight passed.",flush=True)
    build("tetra")
    folded.save4(path)
    def one(p):
        with path.open('rb') as inp:
            r=subprocess.run([work/'tetra',str(p)],stdin=inp,stdout=-1,stderr=-1,check=True,env=env)
        if r.stdout:raise ValueError("Unexpected residual patterns: "+str(r.stdout[:160]))
        stats=[list(map(int,line.split())) for line in r.stderr.decode().splitlines()]
        assert len(stats)==4 and all(y[2]==122752 and y[4]==0 for y in stats)
        return [row[3] for row in stats]
    with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as ex:
        checks=list(ex.map(one,primes))
    print("Tetrahedron tests",len(checks),"primes. Representative counts after pruning",sorted(set(map(tuple,checks))))
    print("Independent-arrow exclusion passed.")
if __name__=="__main__":
    if not __debug__:raise RuntimeError("Use Python with assertions")
    with tempfile.TemporaryDirectory(prefix="peaches-edge-") as folder:
        run(Path(folder), min(8,max(1,int(sys.argv[1]) if len(sys.argv)>1 else 4)))
