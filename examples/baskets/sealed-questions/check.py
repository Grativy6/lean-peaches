"""Compare every routed interview byte for byte in two Rust profiles."""
from data import ROOT, ledger, output, must, barriers
from tempfile import TemporaryDirectory
from pathlib import Path
import hashlib,os,subprocess
def main():
    openings,_=barriers()
    must(openings==147,'coverage')
    pools=ledger()
    lines=[f'{u} {c}\n'.encode() for u,ts in pools.items() for c,_ in ts]
    expected=output(pools)
    must(len(lines)==96 and len(expected.splitlines())==2304,'census')
    valid=b''.join(lines)
    bad=[b'',valid+lines[0],b''.join(lines[1:]),valid+b'70000 1\n',valid+b'12 9 3\n',
         b'x'*4100,b'\xff',valid.replace(lines[0],b'2048 0\n'),valid.replace(lines[0],b'447 4\n'),
         valid.replace(lines[0],b'447 15\n')]
    header=b'One full record plus three fixed replies | 46080 normalized checks | 0 successes\n'
    with TemporaryDirectory() as tmp:
        path=Path(tmp)/('talk.exe' if os.name=='nt' else 'talk')
        def run(body):return subprocess.run([path],input=body,capture_output=True,timeout=120)
        for profile in (0,3):
            subprocess.run(['rustc','--edition=2021','-Dwarnings','-C','overflow-checks=yes',
                '-C',f'opt-level={profile}',str(ROOT/'reader/interview.rs'),'-o',str(path)],check=True,timeout=150)
            for data in (valid,b''.join(reversed(lines))):
                got=run(data)
                must(got.returncode==0 and got.stdout==header+expected and not got.stderr,('stream',got.stderr))
            for j,data in enumerate(bad):
                got=run(data)
                must(got.returncode==2 and not got.stdout,('rejection',j))
            print(header.decode().strip())
            print('PASS profile',profile,'both orders,',len(bad),'negative controls. 2304 interviews',hashlib.sha256(expected).hexdigest())
if __name__=='__main__':main()
