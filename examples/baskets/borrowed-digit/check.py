"""Check the corner and witness types with debug and release builds."""
from data import ROOT,require,pattern,witnesses,kind,cases,exactfit
from itertools import combinations
from tempfile import TemporaryDirectory
from pathlib import Path
import os,subprocess,json,hashlib

def read(programs,raw,valid=True):
    pairs=[]
    for p in programs:
        result=subprocess.run([p],input=raw,capture_output=True,timeout=15)
        require(result.returncode==(0 if valid else 2),(p,result.stderr[:125]))
        pairs.append((result.stdout,result.stderr))
    require(pairs[0]==pairs[1],'optimization drift')
    return pairs[0][0].decode('ascii').splitlines()

def encode(points):return ''.join(f'{x},{y}\n' for x,y in points).encode()
def main():
    with TemporaryDirectory() as temp:
        programs=[]
        for level in ['debug','release']:
            cmd=['cargo','build','--locked','--offline','--quiet','--target-dir',temp]
            if level=='release':cmd.append('--release')
            env=dict(os.environ,RUSTFLAGS='-Dwarnings -C overflow-checks=true',CARGO_BUILD_JOBS='2')
            subprocess.run(cmd,cwd=ROOT/'reader',check=True,timeout=140,env=env)
            programs.append(Path(temp)/level/('five-boxes'+('.exe' if os.name=='nt' else '')))
        checks=0
        stream=hashlib.sha256()
        for label,pts in cases():
            for points in (pts,pts[::-1]):
                report,letters=read(programs,encode(points))
                center,*counts=map(int,report.split())
                require('HEPD'[center]==kind(points),'center type')
                direct=pattern(points)
                require(letters==direct and len(letters)==1024 and [direct.count(c) for c in 'HEPD']==counts,'corner classes')
                if points is pts:print(label,'H E P D',*counts)
                stream.update(letters.encode())
                checks+=len(letters)
        for pts in witnesses():
            r,_=read(programs,encode(pts))
            require('HEPD'[int(r.split()[0])]==kind(pts)==exactfit(pts),'witness')
        for bad in [b'',b'a,4',b'1,2,3',b'\xff',b'0,0\n'*6,b' '*513,b'1000000000000000001,0\n'+b'0,0\n'*4]:
            read(programs,bad,False)
        print('PASS',checks,'corner labels per Rust build, two input orders, 2 witnesses and 7 invalid inputs per build.')
        print('SHA256 of corner labels',stream.hexdigest())
        print('The ordered-ring argument covers the interiors independently of this finite check.')

if __name__=='__main__':main()
