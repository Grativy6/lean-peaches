"""Exact grid search, contact checks and illustrative paths. No external packages."""
from crosscheck import ROOT, require, data, validate, digest
from fractions import Fraction as F
from itertools import combinations
from tempfile import TemporaryDirectory
from pathlib import Path
import json,math,subprocess

Q=(2,11,22,57)
T=(30,39,50)
U=(54,56,61)
LIMITS={'winning':F(497,2792),'original':F(3,431)}

def build(d,level):
    out=d/('strip'+str(level))
    subprocess.run(['rustc','--edition=2021','-Dwarnings','-C','overflow-checks=true',
                    '-C','opt-level='+str(level),str(ROOT/'strip.rs'),'-o',out],timeout=60,check=True)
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
def sides(points):
    return max(abs(x-s)+abs(y-t) for (x,y),(s,t) in combinations(points,2))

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
def turn(lines):
    a,b=(math.atan2(float(u),float(v)) for u,v,k in lines)
    return 180-abs(a-b)*180/math.pi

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

def check_contacts(pts,name,plan,base):
    c=LIMITS[name]
    d=plan['D']
    a,b=plan['end']
    v=plan['hinge']
    ids=Q+(U if name=='winning' else T)
    require(d>0 and area(v,a,b)!=0,'joint')
    require(all((x-300*d)**2+y**2<=(d*1000)**2 for x,y in [v,a,b]),'right disk')
    if name=='original':
        require(all((x+300*d)**2+y**2<=(d*1000)**2 for x,y in [v,a,b]),'shared lens')
    residual={}
    for arm,hits in zip(plan['end'],plan['hits'],strict=True):
        require({i for i,p in enumerate(pts) if clip(p,v,arm,d,c)}=={v[0] for v in hits},'finite segment')
        for i,x,y in hits:
            require(i not in residual and area(v,arm,(x,y))==0,'contact line')
            require(all(min(l,r)<=m<=max(l,r) for l,m,r in zip(v,[x,y],arm)),'bounded arm')
            dx,dy=x-d*pts[i][0],y-d*pts[i][1]
            residual[i]=F(1,2)-F(max(abs(dx),abs(dy)),d)
            require(residual[i]>=c,'fails requested margin')
            if residual[i]==c:require(abs(dx)==abs(dy),'two active edges')
    active=sorted(i for i in residual if residual[i]==c)
    require(sorted(residual)==sorted(ids) and active==([11,22,57] if name=='winning' else list(T)),'active')
    require(all(not clip(pts[i],v,arm,d,c+F(1,1000000)) for i in active for arm in [a,b]),'near miss')
    lines=geometry(plan)
    require(join(*lines)==tuple(F(x,d) for x in v),'junction')
    print(name,'margin',c,'turn %.10f, previously %.10f'%(turn(lines),turn(geometry(base))),'forced edge controls',active)
    print('Minimum nearest-edge clearance across the supplied finite contacts',min(residual.values()))

def interpolate(start,end,n):
    return [tuple((a*(1000-n)+b*n)/1000 for a,b in zip(s,t)) for s,t in zip(start,end)]
def path(P,name,plan,base):
    """The illustration may extend the tips to x=-1000 to preserve contacts."""
    ids=U if name=='winning' else T
    start,end=geometry(base),geometry(plan)
    for n in range(1001):
        lines=interpolate(start,end,n)
        corner=join(*lines)
        goal=LIMITS[name]*n/1000
        ok=[]
        for line,idx in zip(lines,(Q,ids)):
            u,v,k=line
            require(abs(u)+abs(v)==1,'normal changed sign')
            for j in idx:
                offset=error(line,P[j])
                hit=(P[j][0]-offset*(1 if u>0 else -1),P[j][1]-offset)
                require(error(line,hit)==0 and -1000<hit[0]<corner[0],'arm extent')
                ok.append(F(1,2)-abs(offset))
        require(min(ok)==goal,'clearance on interpolated track')
    print('PASS all 1,001 settings including both endpoints for',name)

def census(P):
    # An independent determinant bound on each of a quartet's four triangles.
    triples={}
    for key in combinations(range(len(P)),3):
        p=tuple(P[i] for i in key)
        triples[key]=F(abs(area(*p)),sides(p))
    best=F(899,1396)
    hits=[]
    n=0
    for a,b,c,d in combinations(range(62),4):
        n+=1
        if (triples[a,b,c]<=best and triples[a,b,d]<=best and
            triples[a,c,d]<=best and triples[b,c,d]<=best):
            hits.append((a,b,c,d))
    require(hits==[Q] and triples[11,22,57]==best and triples[T]==F(425,431),'triangle screen')
    print('PASS',len(triples),'triangle bounds,',n,'quartets, sole survivor',Q)
    return triples

def main():
    rows=data()
    require(digest(ROOT/'examples/70-32.csv')=='1023acfd20b2134154b84120c0e23dd8c026095d0f24253339812652927db92e','source')
    require(digest(ROOT/'examples/corners.json')=='79a5679ceae16633f95b507795e8babf3cfe04524dbdfeba66fb5705e30ee319','earlier witnesses')
    require(len(validate(rows))==3,'trial names')
    P=[x[:2] for x in rows]
    plans=json.loads((ROOT/'examples/clearance.json').read_bytes())
    previous=json.loads((ROOT/'examples/corners.json').read_bytes())
    triples=census(P)
    for name,prior in [('winning','best'),('original','same')]:
        check_contacts(P,name,plans[name],previous[prior])
        path(P,name,plans[name],previous[prior])
    with TemporaryDirectory() as tmp:
        progs=[build(Path(tmp),v) for v in [0,3]]
        def query(ps):
            raw=''.join(f'{x},{y}\n' for x,y in ps).encode()
            a,b,m=map(int,both(progs,raw).split())
            return F(a,b),m
        for perm in (P,P[::-1],P[17:]+P[:17]):
            expected=sum(1<<perm.index(P[i]) for i in Q)
            require(query(perm)==(F(899,1396),expected),'four-way minimum')
        for key in (T,U,(11,22,57)):
            require(query([P[i] for i in key])==(triples[key],7),'three-way minimum')
        for malformed in [b'0,0\n0,0\n1,1',b'0,0\n',b'0,0\n1,1\n2,10001',b'1,2,3',
                          b'a,0',b'\xff',b' '*2049,''.join(f'{i},0\n' for i in range(63)).encode()]:
            both(progs,malformed,2)
        print('PASS Rust projection-order sweep at opt levels 0 and 3, three field orders, three triples, eight rejections per build.')

if __name__=='__main__':main()
