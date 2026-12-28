"""Independent decimal reconstruction and a receipt-only line search.
Requires only Python 3.11+ and a Rust compiler. No model or internet access.
"""
from decimal import Decimal as D,localcontext
from pathlib import Path
import itertools,subprocess,tempfile
from crosscheck import data,require,ROOT

def atan_inv(n):
    a=D(1)/n
    part=a
    total=D(0)
    for i in range(90):
        total+=part/(2*i+1)
        part*=-a*a
    return total

def rotation(theta):
    a,b=D(1),theta
    c,s=a,b
    for i in range(1,100):
        a*=-theta*theta/((2*i)*(2*i-1))
        b*=-theta*theta/((2*i+1)*(2*i))
        c+=a
        s+=b
    return c,s

def simulate(overlap,angle,precision=60):
    with localcontext() as ctx:
        ctx.prec=precision
        pi=16*atan_inv(5)-4*atan_inv(239)
        c,s=rotation(pi*(3-D(5).sqrt()))
        u,v=rotation(pi*angle/180)
        a=1-D(overlap)/100
        pts=[]
        x,y=D(1),D(0)
        for i in range(377):
            r=((D(i)+D('0.5'))/377).sqrt()
            pts.append((x*r,y*r,i))
            x,y=c*x-s*y,s*x+c*y
        minimum=min((x-z)**2+(y-w)**2 for (x,y,_),(z,w,_) in itertools.combinations(pts,2))
        left=[(x-a,y,i) for x,y,i in pts if (x-2*a)**2+y*y<=1]
        right=[(x*u-y*v+a,x*v+y*u,i) for x,y,i in pts if (x*u-y*v+2*a)**2+(x*v+y*u)**2<=1]
        rows=[]
        raw=[]
        for x,y,i in left:
            for z,w,j in right:
                if 9*((x-z)**2+(y-w)**2)<minimum:
                    raw.append(((x+z)*500,(y+w)*500))
                    rows.append((round((x+z)*500),round((y+w)*500),i,j))
        require(len({r[2] for r in rows})==len({r[3] for r in rows})==len(rows),'pairs not disjoint')
        if rows:require(min(abs(abs(t-round(t))-D('.5')) for q in raw for t in q)>D('1e-10'),'rounding tie')
        return rows

def cert(points,w):
    top=0
    for i,(ax,ay) in enumerate(points):
        for j in range(i+1,len(points)):
            bx,by=points[j]
            count=0
            for cx,cy in points[j+1:]:
                area=abs((bx-ax)*(cy-ay)-(by-ay)*(cx-ax))
                bound=abs(bx-ax)+abs(cx-ax)+abs(by-ay)+abs(cy-ay)
                count+=area<=w*bound
            top=max(top,count)
    return min(len(points),top+2)

def hit(p,u,v,h,w):
    x,y=p
    return abs(2*(u*x+v*y)-h)<=w*(abs(u)+abs(v))

def build(d,level):
    p=d/('line'+str(level))
    subprocess.run(['rustc','--edition=2021','-Dwarnings','-C','overflow-checks=true',
        '-C','opt-level='+str(level),str(ROOT/'gaps.rs'),'-o',p],check=True,timeout=40)
    return p

def rust(programs,raw,code=0):
    answers=[]
    for p in programs:
        r=subprocess.run([p],input=raw,capture_output=True,timeout=12)
        require(r.returncode==code,(code,r.stderr))
        answers.append((r.stdout,r.stderr))
    require(answers[0]==answers[1],'builds disagree')
    return answers[0][0].decode()

def check(progs,pts,expected=None):
    raw=''.join(f'{x},{y}\n' for x,y in pts).encode()
    text=rust(progs,raw)
    results=[]
    for w,line in enumerate(text.splitlines()):
        width,count,u,v,h=map(int,line.split())
        require(w==width and (u,v)!=(0,0),'witness format')
        require(count==sum(hit(p,u,v,h,w) for p in pts),'bad witness')
        require(count<=cert(pts,w),'exceeds certificate')
        results.append(count)
    require(len(results)==2,'incomplete answer')
    if expected is not None:require(expected==results,(pts[:4],results))
    return results

if __name__=='__main__':
    ref=data()
    require(simulate(70,32,60)==ref==simulate(70,32,80),'data disagreement')
    pts=[(x,y) for x,y,i,j in ref]
    require(all((abs(x)+300)**2+y*y<=1000000 for x,y in pts),'outside lens')
    require(min(abs(y) for x,y in pts)==16,'axis')
    print('PASS 62 disjoint pairs from 377 + 377 sites, 60 and 80 decimal digits. Minimum axis distance 16/1000.')
    print('Signed cell centers are the proof input. The numerical generator is a separate finite check.')
    for w,u,v,h in [(0,83,-34,-28976),(1,88,380,83452)]:
        on=[i for i,p in enumerate(pts) if hit(p,u,v,h,w)]
        require(len(on)==cert(pts,w)==2+2*w,'sharpness')
        print('width',w,'u v h',u,v,h,'zero-based hits',on,'maximum',len(on),'unexplained',len(pts)-len(on))
    with tempfile.TemporaryDirectory() as td:
        progs=[build(Path(td),level) for level in [0,3]]
        for part in (pts,pts[::-1],[(y+37,-x+17) for x,y in pts]):
            check(progs,part,[2,4])
        for part,want in [([],[0,0]),([(2,3)],[1,1]),([(1,1),(5,-2)],[2,2]),
                ([(0,0),(1,0),(2,0)],[3,3]),([(0,0),(1,0),(0,1)],[2,3]),
                ([(0,0),(100,0),(0,100)],[2,2])]:
            check(progs,part,want)
        for o,a in [(6,180),(40,0),(40,90),(70,32),(40,180),(25,270),(70,0)]:
            rows=simulate(o,a)
            n=check(progs,[(x,y) for x,y,i,j in rows])
            print('overlap',o,'angle',a,'spots',len(rows),'best exact and rounded',*n)
        for fault in [b'1,1\n1,1\n',b'1,2,3',b'0,10001',b'1,x',b'\n',b'\xff',b' '*8193,
                      ''.join(f'{i},0\n' for i in range(201)).encode()]:
            rust(progs,fault,2)
        print('PASS both Rust builds on a bare point list, reordered and rotated sets, controls and eight malformed cases.')
