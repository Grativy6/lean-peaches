"""Independent checks of the endpoints, closed squares and four chosen points."""
from pathlib import Path
from tempfile import TemporaryDirectory
import itertools, json, math, subprocess
from fractions import Fraction
from crosscheck import data, validate, require, digest, ROOT

def build(d,k):
    output=d/('lines'+str(k))
    subprocess.run(['rustc','--edition=2021','-Dwarnings','-C','overflow-checks=true',
        '-C','opt-level='+str(k),str(ROOT/'lines.rs'),'-o',output],check=True,timeout=40)
    return output

def run(programs,payload,code=0):
    out=[]
    for p in programs:
        r=subprocess.run([p],input=payload,capture_output=True,timeout=12)
        require(r.returncode==code,('exit status',r.stderr))
        out.append((r.stdout,r.stderr))
    require(out[0]==out[1],'build mismatch')
    return out[0][0].decode()

def read(progs,P):
    text=run(progs,''.join(f'{x},{y}\n' for x,y in P).encode())
    rows=[tuple(map(int,line.split())) for line in text.splitlines()]
    require(len(rows)==2 and [r[0] for r in rows]==[0,1] and all(len(r)==5 for r in rows),'row format')
    return rows

def det(p,q,r):
    return (q[0]-p[0])*(r[1]-p[1])-(q[1]-p[1])*(r[0]-p[0])

def between(p,q,r):
    return det(p,q,r)==0 and all(min(x,y)<=z<=max(x,y) for x,y,z in zip(p,q,r))

def cell(p,z,d,w):
    return all(2*abs(d*x-y)<=d*w for x,y in zip(p,z))

def clip(p,a,b,d,w):
    # Clip the actual finite segment to the square using exact fractions.
    low,high=Fraction(0),Fraction(1)
    for z,x,y in zip(p,a,b):
        m=2*d*z-2*x
        dx=2*(y-x)
        if not dx:
            if abs(m)>w*d:return False
        else:
            l,r=sorted((Fraction(m-w*d,dx),Fraction(m+w*d,dx)))
            low,high=max(low,l),min(high,r)
    return low<=high

def check(P,table,w):
    d=table['D']
    knot=table['hinge']
    ends=table['end']
    require(d>0 and det(knot,*ends)!=0,'real turn')
    for x,y in [knot,*ends]:
        require((abs(x)+300*d)**2+y*y<=(1000*d)**2,'outside common lens')
    found=set()
    for b,rows in zip(ends,table['hits'],strict=True):
        actual={i for i,p in enumerate(P) if clip(p,knot,b,d,w)}
        require(actual=={s[0] for s in rows},'line extension or missed cells')
        require(not found & actual,'reuse')
        found.update(actual)
        for i,x,y in rows:
            require(between(knot,b,[x,y]) and cell(P[i],[x,y],d,w),'bad touch')
    vec=[[x-knot[0],y-knot[1]] for x,y in ends]
    dot=sum(i*j for i,j in zip(*vec))
    print('width',w,'hits',sorted(found),'corner opening',round(math.degrees(math.atan2(abs(det(knot,*ends)),dot)),5),'degrees')
    return found

def inside(P,idx):
    # The orientation of three points is affine in each individual coordinate.
    # The extremes over four independently chosen squares occur at corners.
    # Scale by two to make their eight coordinates integral.
    def corners(i):
        x,y=P[i]
        return [(2*x+j,2*y+k) for j,k in itertools.product((-1,1),repeat=2)]
    least=None
    for mid,a,b,c in itertools.product(*(corners(i) for i in idx)):
        ds=[det(a,b,mid),det(b,c,mid),det(c,a,mid)]
        require(all(d>0 for d in ds),'outside the three outer points')
        least=min(ds+[least]) if least is not None else min(ds)
    print('PASS all 256 corner choices for the four boxes. Smallest signed determinant on doubled coordinates',least)

if __name__=='__main__':
    rows=data()
    require(digest(ROOT/'examples/70-32.csv')=='1023acfd20b2134154b84120c0e23dd8c026095d0f24253339812652927db92e','original report')
    require(len(validate(rows))==24,'trial')
    P=[(x,y) for x,y,_,_ in rows]
    T=json.loads((ROOT/'examples/witnesses.json').read_bytes())
    exact=check(P,T['exact'],0)
    rounded=check(P,T['rounded'],1)
    inside(P,T['chosen'])
    require((len(exact),len(rounded))==(4,7),'witness size')
    with TemporaryDirectory() as td:
        progs=[build(Path(td),k) for k in (0,3)]
        for k,ps in enumerate([P,P[::-1],[(y+17,-x+42) for x,y in P]]):
            pts={ps.index((P[i][1]+17,-P[i][0]+42) if k==2 else P[i]) for i in (2,11,22,57)}
            r=read(progs,ps)
            require(r==[(0,2,1891,0,4),(1,4,1,sum(1<<i for i in pts),7)],r)
        print('PASS both Rust readers. Exact 2 and 4. Rounded 4 and 7. Unique rounded quartet at zero-based rows 2,11,22,57.')
        for w,g in [(0,exact),(1,rounded)]:
            for i in set(range(62))-g:
                got=read(progs,[P[j] for j in sorted(g|{i})])[w]
                require(got[-1]==len(g),'extra cell')
            print('PASS all',62-len(g),'possible single additions at width',w)
        s=read(progs,[P[i] for i in T['chosen']])
        require(s[0][-1]==s[1][-1]==4,'loose lines')
        for fault in [b'1,2\n1,2\n',b'0,0,0',b'0,10001',b'1,x',b'\n',b'\xff',b' '*2049,
                      ''.join(f'{i},0\n' for i in range(64)).encode()]:
            run(progs,fault,2)
        print('PASS two loose lines fit the chosen four. Eight malformed cases rejected per build.')
