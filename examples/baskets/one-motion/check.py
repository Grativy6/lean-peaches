"""Compare the whole event stream, one byte per event."""
from data import ROOT,require,scan
import tempfile,subprocess,os,hashlib
from pathlib import Path

def main():
    counts,seq,_=scan()
    with tempfile.TemporaryDirectory() as tmp:
        exe=Path(tmp)/('events.exe'if os.name=='nt'else'events')
        for lev in [0,3]:
            subprocess.run(['rustc','--edition=2021','-Dwarnings','-C','overflow-checks=yes',
                '-C',f'opt-level={lev}',str(ROOT/'reader/events.rs'),'-o',str(exe)],check=True,timeout=130)
            def run(msg):
                return subprocess.run([exe],input=msg,capture_output=True,timeout=60)
            result=run(b'0')
            require(result.returncode==0 and result.stdout==seq and not result.stderr,'order mismatch')
            print('PASS profile',lev,'all',len(seq),'crossings',hashlib.sha256(seq).hexdigest())
            for raw in [b'',b'0.1',b'-10000001',b'10000001',b'1'*65,b'\xff']:
                r=run(raw)
                require(r.returncode==2 and not r.stdout,'invalid input')
            r=run(b'-2000000')
            require(r.returncode==2 and not r.stdout and r.stderr.startswith(b'different '),'changed ellipse')
            print('REJECT moved constant at event, x and y indices',r.stderr.decode().strip())
    print('Python merges independently computed time bounds. Rust walks the grid by corner signs.')
    print('The comparison checks order. Shared exact instants are established in the formal proofs.')
if __name__=='__main__':main()
