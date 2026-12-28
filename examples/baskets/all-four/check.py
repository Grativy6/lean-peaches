"""Check every subset in two builds against a separate classifier."""
from data import ROOT,require,classify
from pathlib import Path
from tempfile import TemporaryDirectory
import os,subprocess,hashlib
def main():
    expected=[]
    for n in range(12):
        expected.append(''.join(classify(m,n)+'\n'for m in range(32768)).encode())
    with TemporaryDirectory()as f:
        reader=Path(f)/('stamps.exe' if os.name=='nt' else 'stamps')
        for opt in [0,3]:
            subprocess.run(['rustc','--edition=2021','-Dwarnings','-C','overflow-checks=yes',
                '-C',f'opt-level={opt}',str(ROOT/'reader/stamps.rs'),'-o',str(reader)],check=True,timeout=120)
            def run(b):return subprocess.run([reader],input=b,capture_output=True,timeout=20)
            for n,ref in enumerate(expected):
                r=run(str(n).encode())
                require(r.returncode==0 and r.stdout==ref and not r.stderr,n)
                print('PASS',opt,n,'places',len(ref.splitlines()),hashlib.sha256(ref).hexdigest())
            for b in [b'',b'?',b'1.5',b'12',b'-1',b'\xff',b'1'*70]:
                r=run(b);require(r.returncode==2 and not r.stdout,'out of range')
    print('PASS seven invalid inputs per build. Both builds match on 393216 masks and precisions each.')
    print('Counts assume correct axis tags and reference transition times.')
if __name__=='__main__':main()
