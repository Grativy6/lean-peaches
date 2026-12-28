"""Rebuild two offline Rust profiles and check all 650 coordinate comparisons."""
from tempfile import TemporaryDirectory
from pathlib import Path
import os,subprocess,hashlib
from data import I,packet,pairs,ROOT,require

def ledger(rows):
    return ''.join(' '.join(map(str,row))+'\n' for row in rows).encode()
def program(b,src,status=0):
    r=subprocess.run([b],input=src,capture_output=True,timeout=20)
    require(r.returncode==status,(status,r.stderr[:120]))
    return r.stdout if not status else r.stderr
def check():
    rows=[]
    ref=[]
    for i in I:
        p,q,_=packet(i)
        rows.append([i,*p,*q])
        for d in range(13):
            g=10**d
            cmp=''.join('=' if round(a*g)==round(b*g) else '!' for a,b in zip(pairs(p),pairs(q)))
            ref.append(f'{i} {d} {cmp}\n')
    expected=''.join(ref).encode()
    controls=[(b'',b'missing row'),(ledger(rows+rows[:1]),b'extra row'),(b'* '*8600,b'size or encoding'),
             (ledger(rows[::-1]),b'schedule'),(b'0 x\n',b'number')]
    for k,j,msg in [(1,0,'arms'),(2,11,'arms'),(3,8,'denominator'),(4,24,'curve'),(5,12,'curve'),(6,7,'denominator')]:
        a=[r[:]for r in rows]
        a[j][k]=0 if k%3==0 else a[j][k]+1
        controls.append((ledger(a),msg.encode()))
    a=[r[:]for r in rows];a[3][4:]=a[4][4:]
    controls.append((ledger(a),b'separated'))
    scaled=[[r[0],*(3*x for x in r[1:4]),*(7*y for y in r[4:])]for r in rows]
    with TemporaryDirectory() as tmp:
        for profile in ['debug','release']:
            env=dict(os.environ,RUSTFLAGS='-Dwarnings -C overflow-checks=true',CARGO_BUILD_JOBS='2')
            cmd=['cargo','build','--quiet','--offline','--locked','--target-dir',tmp]
            if profile=='release':cmd.append('--release')
            subprocess.run(cmd,cwd=ROOT/'reader',check=True,env=env,timeout=140)
            exe=Path(tmp)/profile/('dial-reader'+('.exe' if os.name=='nt' else ''))
            require(program(exe,ledger(rows))==program(exe,ledger(scaled))==expected,profile)
            for j,(s,m) in enumerate(controls):
                require(program(exe,s,2).strip()==m,('control',j))
            print('PASS',profile,'two homogeneous scalings,',len(controls),'rejected controls, same 650 labels')
    print('SHA256',hashlib.sha256(expected).hexdigest())
    print('The wrong-point control stays on its ellipse. It fails the shared-report test.')
    print('These point witnesses alone do not exclude every ellipse.')
if __name__=='__main__':check()
