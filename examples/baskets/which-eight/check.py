"""Compare two checked builds to the binomial formula, over every subrecord."""
from data import ROOT,require,symbols
from math import comb
from pathlib import Path
from tempfile import TemporaryDirectory
import os,subprocess,hashlib
def table(tags):
    def answer(mask):
        x=sum((mask>>j)&1 for j,c in enumerate(tags)if c=='x')
        y=mask.bit_count()-x
        return sum(comb(x,j)*comb(y,8-j)for j in range(3,6))
    return ''.join(f'{answer(i)}\n' for i in range(1<<len(tags))).encode()
def main():
    cases=[symbols(),symbols()[::-1],'xy'*8,'x'*16,'y'*16,'xy','yyyyxxxx','xxxxyyy','yyyxxxxx']
    expected=[table(c) for c in cases]
    with TemporaryDirectory()as f:
        reader=Path(f)/('subsets.exe' if os.name=='nt' else 'subsets')
        for opt in [0,3]:
            subprocess.run(['rustc','--edition=2021','-Dwarnings','-C','overflow-checks=yes',
                '-C',f'opt-level={opt}',str(ROOT/'reader/subsets.rs'),'-o',str(reader)],check=True,timeout=120)
            def run(b):return subprocess.run([reader],input=b,capture_output=True,timeout=20)
            for c,ref in zip(cases,expected):
                r=run(c.encode())
                require(r.returncode==0 and r.stdout==ref and not r.stderr,c)
                print('PASS',opt,c,len(ref.splitlines()),hashlib.sha256(ref).hexdigest())
            for b in [b'',b'?',b'xyz',b'X',b'y\n',b'\xff',b'x'*17]:
                r=run(b);require(r.returncode==2 and not r.stdout,'invalid input')
    print('PASS seven invalid inputs per build. All',sum(2**len(c)for c in cases),'subsets per build agree.')
    print('The reader assumes the wall labels and timestamps are correct. It checks counts only.')
if __name__=='__main__':main()
