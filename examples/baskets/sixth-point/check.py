"""Read every live stencil and compare integer ranks."""
from data import require,ROOT,SETS,flags,sites
from tempfile import TemporaryDirectory
from pathlib import Path
import os,subprocess,hashlib
def source(pts,h):
    return (' '.join(map(str,[h]+[q for p in pts for q in p]))+'\n').encode()
def main():
    valid=[(title,source(pts,h),flags(sites(pts,h)))for title,pts,h in SETS]
    with TemporaryDirectory()as folder:
        p=Path(folder)/('reader.exe' if os.name=='nt' else 'reader')
        for opt in [0,3]:
            subprocess.run(['rustc','--edition=2021','-Dwarnings','-C','overflow-checks=yes',
                    '-C',f'opt-level={opt}',str(ROOT/'reader/rows.rs'),'-o',str(p)],check=True,timeout=120)
            def run(data):return subprocess.run([p],input=data,capture_output=True,timeout=30)
            for title,src,expected in valid:
                r=run(src)
                require(r.returncode==0 and r.stdout==expected and not r.stderr,'rank labels')
                print('PASS',opt,title,len(expected),'ranks',hashlib.sha256(r.stdout).hexdigest())
            for data in [b'',b'?',b'0 '*13,b'3 '*12,b'-1 '*13,b'33 '*13,b'0'*513,b'\xff']:
                r=run(data);require(r.returncode==2 and not r.stdout,'input')
    print('PASS 186624 ranks per Rust profile. Eight malformed inputs rejected in both builds.')
    print('Python and Rust use different column orders and elimination formulas.')
if __name__=='__main__':main()
