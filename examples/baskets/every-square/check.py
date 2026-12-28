"""Every horizontal row, two integer algorithms and two Rust builds."""
from data import ROOT,require,direct
from tempfile import TemporaryDirectory
from pathlib import Path
import subprocess,os,hashlib

def main():
    ref=direct()
    with TemporaryDirectory() as folder:
        exe=Path(folder)/('reader.exe' if os.name=='nt' else 'reader')
        for level in [0,3]:
            subprocess.run(['rustc','--edition=2021','-Dwarnings','-C','overflow-checks=yes',
                '-C',f'opt-level={level}',str(ROOT/'reader/rows.rs'),'-o',str(exe)],check=True,timeout=100)
            def run(raw):
                return subprocess.run([exe],input=raw,capture_output=True,timeout=55)
            r=run(b'0')
            require(r.returncode==0 and not r.stderr,'reader')
            j=0
            for row in ref:
                end=j+row['rows']*8
                require(hashlib.sha256(r.stdout[j:end]).hexdigest()==row['sha'],row['places'])
                j=end
            require(j==len(r.stdout)==502160*8,'row count')
            print('PASS Rust optimization level',level,'all 502160 rows',hashlib.sha256(r.stdout).hexdigest())
            for inp in [b'',b'0.1',b'x',b'-10000001',b'10000001',b'9'*70,b'\xff']:
                r=run(inp)
                require(r.returncode==2 and not r.stdout,'input control')
            # This narrow shift misses one side of a six-place cell.
            r=run(b'-3000000')
            require(r.returncode==2 and not r.stdout and r.stderr.startswith(b'mismatch 6 '),'changed conic')
            print('REJECT shifted constant',r.stderr.decode().strip())
            print('PASS seven invalid inputs')
    print('Python solves the original quadratic by integer square root. Rust bisects both curves.')
    print('Both use the displayed conic coefficients. The finite check is independent of the strip partition.')

if __name__=='__main__':main()
