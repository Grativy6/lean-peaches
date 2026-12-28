"""Test the integer pivot calculation against the exact rational adjustment."""
from data import ROOT,R,require,tuning,combinations
from tempfile import TemporaryDirectory
from pathlib import Path
import os,subprocess
def main():
    with TemporaryDirectory()as f:
        reader=Path(f)/('tilt.exe' if os.name=='nt' else 'tilt')
        for opt in [0,3]:
            subprocess.run(['rustc','--edition=2021','-Dwarnings','-C','overflow-checks=yes',
                '-C',f'opt-level={opt}',str(ROOT/'reader/tilt.rs'),'-o',str(reader)],check=True,timeout=120)
            def run(b):return subprocess.run([reader],input=b,capture_output=True,timeout=20)
            total=0
            for n in range(3,17):
                resp=run(str(n).encode())
                require(resp.returncode==0 and not resp.stderr,n)
                lines=resp.stdout.splitlines();cases=list(combinations(range(n+1),3))
                require(len(lines)==len(cases),'coverage')
                for row,grp in zip(lines,cases):
                    i,j,k,l,u=map(int,row.split())
                    require((i,j,k)==grp and 2870000<l<tuning(*(R(t,n)for t in grp))<u<3300000,'tilt')
                    total+=1
            for b in [b'',b'?',b'1.5',b'17',b'2',b'\xff',b'1'*70]:
                r=run(b);require(r.returncode==2 and not r.stdout,'invalid')
            print('PASS profile',opt,'bounds for',total,'triples and seven invalid inputs')
    print('All grids 4..17 passed. Real numbers between samples are covered in the formal result.')
if __name__=='__main__':main()
