"""Cross-check direct line intersections at 33 decimal places of timing."""
from data import record,precision,PLAN,R,ROOT,require
import hashlib,subprocess,os
from tempfile import TemporaryDirectory
from pathlib import Path

def main():
    g=10**33
    lower,upper,m=precision()
    jumps=sorted(set(i*10**16 for i in range(-1900,1901))|
                 {k for r in (lower,upper) for k in (r,-r)})
    times=[i*10**29+delta for i in PLAN for delta in jumps]
    frames=[record(R(t,g)) for t in times]
    src=''.join(str(t)+'\n' for t in times).encode()
    require(max(times)<g and min(times)>0,'domain')
    expected=''.join(f'{x} {y}\n' for x,y in frames).encode()
    controls=[b'',b'-1',b'0.01',b'   ',b'noon',b'9'*35,b'\xff',str(g+1).encode()]
    with TemporaryDirectory() as d:
        env=dict(os.environ,RUSTFLAGS='-Dwarnings -C overflow-checks=true',CARGO_BUILD_JOBS='2')
        for mode in ['debug','release']:
            cmd=['cargo','build','--offline','--quiet','--locked','--target-dir',d]
            if mode=='release':cmd.append('--release')
            subprocess.run(cmd,env=env,check=True,cwd=ROOT/'reader',timeout=140)
            p=Path(d)/mode/('timing-reader'+('.exe' if os.name=='nt' else ''))
            c=subprocess.run([p],input=src,capture_output=True,timeout=30)
            require(c.returncode==0 and c.stdout==expected and not c.stderr,'time replay')
            for control in controls:
                bad=subprocess.run([p],input=control,capture_output=True,timeout=10)
                require(bad.returncode==2 and bad.stdout==b'','negative control')
            print('PASS',mode,len(frames),'exact times,',2*len(frames),'coordinate labels,',len(controls),'rejections')
    print('SHA256',hashlib.sha256(expected).hexdigest())
    for i,t in enumerate(PLAN):
        pts=frames[i*len(jumps):(i+1)*len(jumps)]
        print('tick',t,'distinct printed pairs',len(set(pts)))
        require(len(set(pts))==(2 if t==9942 else 1),'nearby cells')
    print('The rational probes straddle the boundary. The continuous proof handles equality and all other shifts.')
if __name__=='__main__':main()
