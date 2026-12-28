"""Compare Rust secant floor bounds to exact rational calculations."""
from data import P,Q,slopes,ROOT,require,combinations
from pathlib import Path
from tempfile import TemporaryDirectory
import os,subprocess,hashlib
def main():
    expected=[]
    for n in range(2,17):
        lines=[]
        for d,p in enumerate((P,Q)):
            s=slopes(p,n)
            for i,j,k in combinations(range(n+1),3):
                a,b=[s[pair]*10**6//1 for pair in [(i,j),(j,k)]]
                lines.append(f'{d} {i} {j} {k} {a} {b}\n')
        expected.append(''.join(lines).encode())
    with TemporaryDirectory()as f:
        reader=Path(f)/('knots.exe' if os.name=='nt' else 'knots')
        for opt in [0,3]:
            subprocess.run(['rustc','--edition=2021','-Dwarnings','-C','overflow-checks=yes',
                '-C',f'opt-level={opt}',str(ROOT/'reader/knots.rs'),'-o',str(reader)],check=True,timeout=120)
            def run(b):return subprocess.run([reader],input=b,capture_output=True,timeout=20)
            for n,ref in enumerate(expected,2):
                r=run(str(n).encode())
                require(r.returncode==0 and r.stdout==ref and not r.stderr,n)
                print('PASS',opt,n,'intervals',len(ref.splitlines()),hashlib.sha256(ref).hexdigest())
            for b in [b'',b'?',b'1.5',b'17',b'1',b'\xff',b'1'*70]:
                r=run(b);require(r.returncode==2 and not r.stdout,'out of range')
    print('PASS seven invalid inputs per build. Rational secants agree with the direct pivot calculation.')
    print('The executable tests cover all triples on grids of 3 through 17 points.')
if __name__=='__main__':main()
