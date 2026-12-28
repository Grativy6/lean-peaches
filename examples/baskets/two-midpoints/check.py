"""Exact contact reconstruction, formula, secant and two independent Rust runs."""
from crosscheck import ROOT,require,data,validate,digest,Q,B,WIDTH,DECOY
from fractions import Fraction as F
from tempfile import TemporaryDirectory
from pathlib import Path
from math import isqrt,degrees,atan
import hashlib,json,subprocess
LIMIT=F(497,2792)

def build(d,level):
    out=d/('corners'+str(level))
    subprocess.run(['rustc','--edition=2021','-Dwarnings','-C','overflow-checks=true',
                    '-C','opt-level='+str(level),str(ROOT/'corners.rs'),'-o',out],timeout=60,check=True)
    return out

def both(programs,raw,rc=0):
    answers=[]
    for program in programs:
        p=subprocess.run([program],input=raw,capture_output=True,timeout=20)
        require(p.returncode==rc,(rc,p.returncode,p.stderr[:160]))
        answers.append((p.stdout,p.stderr))
    require(answers[0]==answers[1],'Rust builds disagree')
    return answers[0][0].decode()

def area(p,q,r):
    return (q[0]-p[0])*(r[1]-p[1])-(q[1]-p[1])*(r[0]-p[0])
def strip(a,b,d):
    x0,y0=a
    x1,y1=b
    u,v=y0-y1,x1-x0
    z=(1 if v>0 else -1)*(abs(u)+abs(v))
    require(z!=0 and v!=0,'vertical or degenerate')
    return F(u,z),F(v,z),F(u*x0+v*y0,z*d)
def geometry(plan):
    return [strip(plan['hinge'],end,plan['D']) for end in plan['end']]
def join(first,second):
    u,v,k=first
    s,t,h=second
    det=u*t-v*s
    return ((t*k-v*h)/det,(u*h-s*k)/det)
def error(line,p):
    u,v,k=line
    return u*p[0]+v*p[1]-k
def clip(p,a,b,d,c):
    """Does a finite segment meet the closed square inset by c?"""
    lo,hi=F(0),F(1)
    radius=(F(1,2)-c)*d
    for z,l,r in zip(p,a,b):
        gap=z*d-l
        if r==l:
            if abs(gap)>radius:return False
        else:
            low,high=sorted(((gap-radius)/(r-l),(gap+radius)/(r-l)))
            lo=max(lo,low)
            hi=min(hi,high)
    return lo<=hi


def angle(plan):
    a,b=plan['end']
    c=plan['hinge']
    p=sum((x-z)*(y-z) for x,y,z in zip(a,b,c))
    require(p>0,'opening is not acute')
    return F(abs(area(c,a,b)),p)


def solve(w):
    # Each line goes through the midpoint of its pinning pair.
    u=(148+w)/789
    v=(641-w)/789
    s=-(438+w)/834
    t=(396-w)/834
    return ((u,v,(-379*u+308*v)/2),(s,t,(874*s-1078*t)/2))


def frontier(c):
    require(0<=c<=LIMIT,'out of range')
    return (339815-894*c-8*c*c)/(187389+3246*c)

def audit(pts,c):
    """Use the integer certificate's extended tips. Check all the cells."""
    w=1-2*c
    d,e=w.denominator,w.numerator
    s=658026
    x,y,z,t=641*d-e,148*d+e,396*d-e,438*d+e
    rise=x*t+y*z
    la=308*x-379*y
    lb=874*t+1078*z
    D=2*s*d*rise
    cx=s*d*(z*la+x*lb)
    cy=s*d*(t*la-y*lb)
    f=10*s*rise
    p=(cx,cy)
    ends=[(cx-f*x,cy+f*y),(cx-f*z,cy-f*t)]
    plan=dict(hinge=p,D=D,end=ends)
    curve=frontier(c)
    require(angle(plan)==curve and curve>F(9,5),'angle')
    lines=solve(w)
    require(tuple(geometry(plan))==lines and join(*lines)==(F(cx,D),F(cy,D)),'midpoint construction')
    require(700*D<cx<900*D,'common endpoint')
    require(2*F(49,733)<w,'decoy')
    j=join(lines[0],(F(-385,733),F(348,733),F(-86352,733)))
    require(132<j[0]<527,'crossing')
    shifts=[(s*e,s*e),(122598*e-280224*d,)*2,(-s*e,)*2,(1499532*d-1670502*e,)*2,
            (s*e,-s*e),(246168*e-94680*d,94680*d-246168*e),(-s*e,s*e)]
    pins=[]
    for idx,(dx,dy) in zip((11,2,22,57,56,54,61),shifts,strict=True):
        a=ends[0 if idx in Q else 1]
        u,v=pts[idx]
        pt=(rise*(2*s*d*u+dx),rise*(2*s*d*v+dy))
        require(area(p,a,pt)==0 and all(min(l,r)<=m<=max(l,r) for l,m,r in zip(p,pt,a)),'contact on segment')
        require(abs(dx)==abs(dy)<=s*e,'contact in square')
        if abs(dx)==s*e:pins.append(idx)
    require(sorted(pins)==[11,22,56,57,61] if c==LIMIT else sorted(pins)==[11,22,56,61],'fifth')
    for target,arm in zip((Q,B),ends):
        require(tuple(i for i,p0 in enumerate(pts) if clip(p0,p,arm,D,c))==target,'other hits')
    return curve,sum(1<<i for i in pins)

def brackets(pts):
    # sqrt(2)/10, not an exact binary or decimal fraction.
    for prec in (1,3,6,12,24,48):
        s=10**prec
        k=isqrt(2*s*s)
        low,high=F(k,10*s),F(k+1,10*s)
        require(50*low**2<1<50*high**2,'bracket')
        if high>LIMIT: high=LIMIT
        l,r=audit(pts,high)[0],audit(pts,low)[0]
        require(2*(high-low)/56<r-l<2*(high-low)/55,'secants')
        if prec==12:print('Irrational example, numerical turn %.10f'%(180-degrees(atan(l))))
    print('PASS nested rational square-root bounds through 48 places, exact secant tests')

def main():
    source=data()
    validate(source)
    P=[r[:2] for r in source]
    require(digest(ROOT/'examples/70-32.csv')=='1023acfd20b2134154b84120c0e23dd8c026095d0f24253339812652927db92e','input')
    zero=json.loads((ROOT/'examples/corners.json').read_text())['best']
    old=json.loads((ROOT/'examples/five.json').read_text())
    target=dict(hinge=tuple(map(int,old['hinge'])),end=[tuple(map(int,r)) for r in old['end']])
    require(frontier(F(0))==angle(zero)==F(339815,187389),'zero endpoint')
    require(frontier(LIMIT)==angle(target)==F(419471661,232137350),'other endpoint')
    brackets(P)
    for trial in [F(-1,10**50),LIMIT+F(1,10**50)]:
        try:frontier(trial)
        except ValueError:pass
        else:raise ValueError('out-of-range control')
    with TemporaryDirectory() as tmp:
        programs=[build(Path(tmp),i) for i in (0,3)]
        raw=''.join(f'{x},{y}\n' for x,y in P).encode()
        ans=both(programs,raw)
        rows=ans.splitlines()
        require(len(rows)==1001,'coverage')
        before=None
        masks=[sum(1<<i for i in t) for t in (Q,B)]
        for j,line in enumerate(rows):
            c=LIMIT*j/1000
            tang,pins=audit(P,c)
            require(list(map(int,line.split()))==[j,tang.numerator,tang.denominator,*masks,pins],('Rust',j))
            if before is not None:
                require(2*LIMIT/1000/56<before-tang<2*LIMIT/1000/55,'step')
            if j in (0,1,500,999,1000):
                print('Position',j,'margin',c,'opening tangent',tang,'turn %.10f'%(180-degrees(atan(tang))))
            before=tang
        print('PASS 1,001 exact connected seams. Two arms by 62 squares each. Both Rust builds. Output SHA256',hashlib.sha256(ans.encode()).hexdigest())
        for rawbad in [b'',b'1,2\n1,2',b'0,10001',b'1,x',b'\n',b'\xff',b' '*2049,
                       raw+b'999,1000\n',raw.replace(b'-510,228',b'-511,228')]:
            both(programs,rawbad,2)
        print('PASS 9 invalid inputs per build, two out-of-range margins and two earlier endpoint ratios')

if __name__=='__main__':main()
