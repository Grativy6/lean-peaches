"""Compare two offline builds of the square reader with independent rational arithmetic."""
from data import yield_designs,packet,ROOT,require
from pathlib import Path
from tempfile import TemporaryDirectory
import os,hashlib,subprocess
def main():
    with TemporaryDirectory() as d:
        for mode in ['debug','release']:
            env=dict(os.environ,RUSTFLAGS='-Dwarnings -C overflow-checks=true',CARGO_BUILD_JOBS='2')
            cmd=['cargo','build','--quiet','--offline','--locked','--target-dir',d]
            if mode=='release':cmd.append('--release')
            subprocess.run(cmd,cwd=ROOT/'reader',check=True,timeout=140,env=env)
            exe=Path(d)/mode/('design-reader'+('.exe' if os.name=='nt' else ''))
            def run(src):
                return subprocess.run([exe],input=src,capture_output=True,timeout=15)
            seq=hashlib.sha256()
            qty=0
            for m,n,e,ts in yield_designs():
                r=run(''.join(f'{n} {v.numerator} {v.denominator}\n'for v in ts).encode())
                expected=''.join('%d %d\n'%packet(t,n) for t in ts).encode()
                require(r.returncode==0 and not r.stderr and r.stdout==expected,(m,n,e,r.stderr[:120]))
                seq.update(expected);qty+=m
            for bad in [b'',b'8 1 0',b'8 -1 2',b'8 0 1\n8 0 2',b'1 1 2\n1 1 3',
                        b'8 0 1\n9 1 1',b'wrong',b'17 0 2',b'2 1 1 x',b'\xff']:
                q=run(bad)
                require(q.returncode==2 and not q.stdout,'invalid schedule')
            print('PASS',mode,qty,'printed pairs and 10 rejected controls',seq.hexdigest())
    print('The reader computes reports and checks their order on the specified input domain. It does not prove the feasibility theorem.')
if __name__=='__main__':main()
