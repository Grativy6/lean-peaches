"""Check the 31-witness intersection reader against a separate winning-set search."""
from data import B, ROOT, families, must
from tempfile import TemporaryDirectory
from pathlib import Path
import hashlib,os,subprocess

def main():
    with TemporaryDirectory()as d:
        reader=Path(d)/('voices.exe' if os.name=='nt' else 'voices')
        def encode(x):return (' '.join(map(str,x))+'\n').encode()
        malformed=[b'',encode(B[:-1]),encode(B+[0]),encode(B[:-1]+[B[0]]),
                   encode([2048]+B[1:]),encode([31]+B[1:]),b'1'*555,b'\xff',b'-1',b'1.5']
        output=''.join(f'{a} {b} {c}\n'for a,b,c in families()).encode()
        must(len(output.splitlines())==1846,'population')
        for opt in (0,3):
            subprocess.run(['rustc','--edition=2021','-Dwarnings','-C','overflow-checks=yes',
              '-C',f'opt-level={opt}',str(ROOT/'reader/voices.rs'),'-o',str(reader)],check=True,timeout=120)
            def run(b):return subprocess.run([reader],input=b,capture_output=True,timeout=20)
            for order in [B,B[::-1]]:
                r=run(encode(order))
                must(r.returncode==0 and r.stdout==output and not r.stderr,'reader output')
            for data in malformed:
                r=run(data)
                must(r.returncode==2 and not r.stdout,'invalid input')
            print('PASS profile',opt,'both orderings,',len(malformed),'rejections and',len(output.splitlines()),'families',hashlib.sha256(output).hexdigest())
    print('Rust used the losing supersets. Python used only the winning cores for its enumeration.')
if __name__=='__main__':main()
