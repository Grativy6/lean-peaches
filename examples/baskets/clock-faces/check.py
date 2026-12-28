"""Compare both clocks’ exact quadratic-root brackets to two Rust builds."""
from data import ROOT,events,stamp,require
from pathlib import Path
from tempfile import TemporaryDirectory
import os,subprocess,hashlib
def main():
    expected=[]
    for n in range(10):
        ref=[]
        for row in events():
            a=row['axis'];j=(row['wall']-1)//2+(8440 if a=='x'else -870)
            t,u=[stamp(int(row[k]),n) for k in ['parent','rival']]
            ref.append(f'{a} {j} {t} {u}\n')
        expected.append(''.join(ref).encode())
    with TemporaryDirectory()as f:
        reader=Path(f)/('events.exe' if os.name=='nt' else 'events')
        for opt in [0,3]:
            subprocess.run(['rustc','--edition=2021','-Dwarnings','-C','overflow-checks=yes',
                '-C',f'opt-level={opt}',str(ROOT/'reader/events.rs'),'-o',str(reader)],check=True,timeout=120)
            def run(b):return subprocess.run([reader],input=b,capture_output=True,timeout=20)
            for n,ref in enumerate(expected):
                r=run(str(n).encode())
                require(r.returncode==0 and r.stdout==ref and not r.stderr,n)
                print('PASS',opt,n,'places',len(ref.splitlines()),hashlib.sha256(ref).hexdigest())
            for b in [b'',b'?',b'1.5',b'10',b'-1',b'\xff',b'1'*70]:
                r=run(b);require(r.returncode==2 and not r.stdout,'out of range')
    print('PASS seven invalid inputs per build. Bisection and the independent square-root brackets agree.')
    print('The executable tests cover timestamp precision 0..9. The theorem handles all nonnegative precisions.')
if __name__=='__main__':main()
