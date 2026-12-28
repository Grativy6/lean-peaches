"""Inspect the exact five-corner fit, the extra turn, and the slope search."""
from crosscheck import ROOT, require, data, validate, digest, Q, B, WIDTH
from fractions import Fraction as F
from tempfile import TemporaryDirectory
from pathlib import Path
import json,math,subprocess
LIMIT=F(497,2792)

def build(d,level):
    out=d/('aperture'+str(level))
    subprocess.run(['rustc','--edition=2021','-Dwarnings','-C','overflow-checks=true',
                    '-C','opt-level='+str(level),str(ROOT/'aperture.rs'),'-o',out],timeout=60,check=True)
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


def angle(plan):
    a,b=plan['end']
    c=plan['hinge']
    p=sum((x-z)*(y-z) for x,y,z in zip(a,b,c))
    require(p>0,'opening is not acute')
    return F(abs(area(c,a,b)),p)

def read_plan():
    raw=json.loads((ROOT/'examples/five.json').read_bytes())
    return {'D':int(raw['D']),'E':int(raw['E']),'hinge':tuple(map(int,raw['hinge'])),
            'end':[tuple(map(int,z)) for z in raw['end']],
            'hits':[[tuple(map(int,z)) for z in rows] for rows in raw['hits']]}

def inspect(P,plan,c,active):
    a,b=plan['end']
    v=plan['hinge']
    d=plan['D']
    require(d>0 and area(v,a,b)!=0,'joint')
    require(all((x-300*d)**2+y*y<=(1000*d)**2 for x,y in [v,a,b]),'right disk')
    require((v[0]+300*d)**2+v[1]**2>(1000*d)**2,'outside shared lens')
    tight=[]
    for arm,records,ids in zip(plan['end'],plan['hits'],[Q,B],strict=True):
        observed={i for i,p in enumerate(P) if clip(p,v,arm,d,c)}
        require(observed==set(ids)==set(z[0] for z in records),'finite contacts')
        for i,x,y in records:
            require(area(v,arm,(x,y))==0 and
                    all(min(l,r)<=m<=max(l,r) for l,m,r in zip(v,(x,y),arm)),'collinear and on arm')
            dx=x-d*P[i][0]
            dy=y-d*P[i][1]
            margin=F(1,2)-F(max(abs(dx),abs(dy)),d)
            require(margin>=c,'margin')
            if margin==c:
                tight.append(i)
                require(abs(dx)==abs(dy),'corner')
    require(sorted(tight)==active,'wrong tight contacts')
    require(join(*geometry(plan))==tuple(F(x,d) for x in v),'line intersection')
    print('PASS clearance',c,'corners',active,'tangent',angle(plan),'turn %.10f'%turn(geometry(plan)))

def solve(w):
    # Each line goes through the midpoint of its pinning pair.
    u=(148+w)/789
    v=(641-w)/789
    s=-(438+w)/834
    t=(396-w)/834
    return ((u,v,(-379*u+308*v)/2),(s,t,(874*s-1078*t)/2))

def track(P,seed,limit):
    require(tuple(geometry(seed))==solve(F(1)) and tuple(geometry(limit))==solve(WIDTH),'endpoints')
    critical=None
    for n in range(1001):
        c=LIMIT*n/1000
        w=1-2*c
        lines=solve(w)
        joint=join(*lines)
        require(840<joint[0]<850 and -88<joint[1]<-85,'joint bounds')
        corners=[]
        for line,group in zip(lines,[Q,B]):
            u,v,k=line
            require(abs(u)+abs(v)==1,'normal')
            for i in group:
                x,y=P[i]
                q=error(line,P[i])
                z=(x-q*(1 if u>0 else -1),y-q)
                require(abs(q)<=w/2 and error(line,z)==0 and -511<z[0]<joint[0],'coordinate')
                if abs(q)==w/2:corners.append(i)
        require(sorted(corners)==sorted([11,22,56,61]+([57] if n==1000 else [])),'active corner count')
        a,b=lines
        u=F(a[0],a[1]);v=F(-b[0],b[1])
        slope=(u+v)/(1-u*v)
        require(slope==(339366+451*w-2*w*w)/(189012-1623*w),'symbolic check')
        require(critical is None or slope<critical,'monotone')
        critical=slope
    print('PASS the same two midpoints and 7 contacts at 1,001 exact widths. The final step adds row 57.')

def run_rust(P):
    with TemporaryDirectory() as tmp:
        programs=[build(Path(tmp),i) for i in (0,3)]
        for pts in (P,P[::-1],P[17:]+P[:17]):
            mask=sum(1<<pts.index(P[i]) for i in Q)
            ids=' '.join(str(i) for i in sorted(pts.index(P[j]) for j in B))
            raw=''.join(f'{x},{y}\n' for x,y in pts).encode()
            text=both(programs,raw)
            require(text.splitlines()==['maximum 4 1',f'quartet {mask}',
                'width 1396 1396 triples 30856 feasible 16','slope 439 395',f'trio {ids}',
                'width 899 1396 triples 30856 feasible 7','slope 612347 551917',f'trio {ids}'],text)
        for payload in [b'',b'1,2\n1,2',b'0,10001',b'1,x',b'\n',b'\xff',b' '*2049,
                        ''.join(f'{i},0\n' for i in range(63)).encode()]:
            both(programs,payload,2)
        print('PASS both Rust builds in three orders. One quartet. 30,856 triples per width. 16 and 7 survive. Eight invalid inputs rejected per build.')

def main():
    rows=data()
    validate(rows)
    for name,h in [('70-32.csv','1023acfd20b2134154b84120c0e23dd8c026095d0f24253339812652927db92e'),
                   ('corners.json','79a5679ceae16633f95b507795e8babf3cfe04524dbdfeba66fb5705e30ee319'),
                   ('clearance.json','e090db9177e89ca4891174489b1e2babe615853fff6dfe62bff6a789a924ebbe')]:
        require(digest(ROOT/'examples'/name)==h,name)
    P=[p[:2] for p in rows]
    p=read_plan()
    seed=json.loads((ROOT/'examples/corners.json').read_bytes())['best']
    before=json.loads((ROOT/'examples/clearance.json').read_bytes())['winning']
    inspect(P,seed,F(0),[11,22,56,61])
    inspect(P,before,LIMIT,[11,22,57])
    inspect(P,p,LIMIT,[11,22,56,57,61])
    require(F(p['E'],p['D'])==WIDTH,'inset width')
    require(angle(before)<angle(p)==F(419471661,232137350)<angle(seed)==F(339815,187389),'ratio')
    x,y=p['hinge']
    require(239698092*x==202579217873*p['D'] and 239698092*y==-20654479409*p['D'],'hinge')
    require([i for i in Q+B if clip(P[i],p['hinge'],p['end'][0],p['D'],LIMIT+F(1,10**12))
             or clip(P[i],p['hinge'],p['end'][1],p['D'],LIMIT+F(1,10**12))]==[2,54],'beyond')
    new=turn(geometry(p));old=turn(geometry(before));base=turn(geometry(seed))
    print('Extra %.10f, saved %.10f, fraction of extra turn saved %.8f'%(new-base,old-new,(old-new)/(old-base)))
    track(P,seed,p)
    run_rust(P)
if __name__=='__main__':main()
