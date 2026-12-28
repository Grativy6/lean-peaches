"""Check the constructive product bounds and two independent Rust builds."""
from data import ROOT,require,pattern,centers,twins,kind,tri,certificate
from itertools import combinations
from tempfile import TemporaryDirectory
from pathlib import Path
import os,subprocess,json,hashlib

def limits():
    c=centers(12)
    def diff(i,j,cx,sg):
        x,y=c[i]
        z,t=c[j]
        if cx==2:return z-x-(t-y)+sg*4
        return (z-x if cx==0 else t-y)+sg*2
    def triangle(i,j,k,sg):
        return diff(j,k,0,sg)*diff(i,j,1,sg)-diff(i,j,0,-sg)*diff(j,k,1,-sg)
    for i,j in combinations(range(5),2):
        require(all(diff(i,j,h,-1)>0 for h in range(3)),(i,j))
    for i,j,k in combinations(range(5),3):
        require(0<triangle(i,j,k,-1)<-tri(c[i],c[j],c[k])<triangle(i,j,k,1),(i,j,k))
    def term(which,axis,sg):
        if which==0:
            amt=triangle(0,2,4,sg)*triangle(1,2,3,sg)
            return amt*diff(0,1,axis,sg)*diff(3,4,axis,sg)
        amt=triangle(0,1,2,sg)*triangle(2,3,4,sg)
        return amt*diff(0,4,axis,sg)*diff(1,3,axis,sg)
    amax=term(1,1,1)-term(0,1,-1)
    dmin=term(1,2,-1)-term(0,2,1)
    require(amax<0<dmin,'uniform sign separation')
    print('On the enlarged boxes, upper bound on Q(1,0)',amax)
    print('On the enlarged boxes, lower bound on Q(1,1)',dmin)
    return amax,dmin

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
    limits()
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
        for d in range(15):
            pts=centers(d)
            for points in (pts,pts[::-1]):
                report,letters=read(programs,encode(points))
                center,*counts=map(int,report.split())
                require('HEPD'[center]==kind(points),'center type')
                direct=pattern(points)
                require(letters==direct and len(letters)==1024 and [direct.count(c) for c in 'HEPD']==counts,'corner classes')
                if points is pts and d>=8:print('places',d,'H E P D',*counts)
                stream.update(letters.encode())
                checks+=len(letters)
        for k in range(-5,6):
            r,_=read(programs,encode(twins(k)))
            require('HEPD'[int(r.split()[0])]==kind(twins(k)),'sweep')
        for bad in [b'',b'a,4',b'1,2,3',b'\xff',b'0,0\n'*6,b' '*513,b'1000000000000000001,0\n'+b'0,0\n'*4]:
            read(programs,bad,False)
        print('PASS',checks,'corner labels per Rust build, two input orders, 11 vertical shifts and 7 invalid inputs per build.')
        print('SHA256 of corner labels',stream.hexdigest())
        print('The ordered-ring argument covers the interiors independently of this finite check.')

if __name__=='__main__':main()
