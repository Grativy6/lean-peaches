"""Exact rational clipping, independent direction sweep and two Rust builds."""
from fractions import Fraction as F
from itertools import product,combinations
import math,json,subprocess,tempfile
from pathlib import Path
from crosscheck import data,validate,digest,ROOT,require
Q=(2,11,22,57)
REST=(30,39,50)
BOXES=[(-674,-644,254,267),(-644,-614,248,260),(-614,-584,242,253),
       (-584,-554,236,246),(-554,-524,230,239),(-524,F(-1019,2),227,232),
       (F(1245,2),700,-54,F(-69,2))]
TARGETS={'best':F(339815,187389),'same':F(104720,207259)}
def build(folder,level):
    out=folder/('probe'+str(level))
    subprocess.run(['rustc','--edition=2021','-Dwarnings','-C','overflow-checks=true',
         '-C','opt-level='+str(level),str(ROOT/'transversals.rs'),'-o',out],check=True,timeout=40)
    return out

def rust(progs,raw,rc=0):
    result=[]
    for path in progs:
        x=subprocess.run([path],input=raw,capture_output=True,timeout=18)
        require(x.returncode==rc,x.stderr[:100])
        result.append((x.stdout,x.stderr))
    require(result[0]==result[1],'builds disagree')
    return result[0][0].decode()

def clip(pt,a,b,d):
    low,high=F(0),F(1)
    for z,x,y in zip(pt,a,b,strict=True):
        m=2*d*z-2*x
        dx=2*(y-x)
        if not dx:
            if abs(m)>d:return False
        else:
            l,r=sorted((F(m-d,dx),F(m+d,dx)))
            low,high=max(low,l),min(high,r)
    return low<=high

def det(a,b,c):return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])

def inspect(P,plan,name):
    d=plan['D']
    p=plan['hinge']
    a,b=plan['end']
    require(d>0 and det(p,a,b)!=0,'corner')
    A=[u-v for u,v in zip(a,p)]
    B=[u-v for u,v in zip(b,p)]
    dot=sum(u*v for u,v in zip(A,B))
    require(dot>0,'opening is acute')
    tangent=F(abs(det(p,a,b)),dot)
    if name in TARGETS:require(tangent==TARGETS[name],'wrong opening')
    for e in [p,a,b]:
        x,y=e
        require((x-300*d)**2+y*y<=(1000*d)**2,'right disk')
        inside=(x+300*d)**2+y*y<=(1000*d)**2
        require(inside==(name!='best' or e!=p),'lens')
    union=set()
    for end,rows in zip([a,b],plan['hits'],strict=True):
        valid={i for i,pt in enumerate(P) if clip(pt,p,end,d)}
        require(valid=={i for i,x,y in rows},'wrong segment hits')
        union.update(valid)
        for i,x,y in rows:
            dev=[2*abs(d*t-c) for t,c in zip(P[i],(x,y))]
            require(max(dev)<=d,'outside cell')
            require(det(p,end,[x,y])==0,'missed line')
            require(all(min(l,r)<=m<=max(l,r) for l,m,r in zip(p,[x,y],end)),'outside arm')
    require(union==set(Q+(REST if name!='best' else (54,56,61))),'wrong seven')
    deg=math.degrees(math.atan(float(tangent)))
    print(name,'hits',sorted(union),'tangent',tangent,'opening %.10f turn %.10f'%(deg,180-deg))
    return tangent

def square(p):
    x,y=p
    return 2*x-1,2*x+1,2*y-1,2*y+1

def intersects(boxes):
    # Restrict (1-t, sign*t) to [0,1]. Each pair of projected boxes
    # contributes a linear inequality for a common level.
    for sign in (1,-1):
        lo,hi=F(0),F(1)
        for a,b in product(boxes,repeat=2):
            x=a[0]-b[1]
            y=a[2]-b[3] if sign==1 else b[2]-a[3]
            if x>0 and y>0:hi=F(-1);break
            if x>0:lo=max(lo,F(x,x-y))
            if y>0:hi=min(hi,F(-x,y-x))
            if lo>hi:break
        if lo<=hi:return True
    return False

def windows():
    # See ARGUMENT.md. Verify coverage by checking both extremes in each x slab.
    require(974**2+F(455,2)**2>1000**2,'leftmost exclusion')
    require(BOXES[0][0]==-674 and BOXES[-2][1]==F(-1019,2) and
            BOXES[-1][0]==F(1245,2) and BOXES[-1][1]==700,'extent')
    require(all(l[1]==r[0] for l,r in zip(BOXES[:-2],BOXES[1:-1])),'intervals')
    for l,r,b,t in BOXES[:-1]:
        require(b<=F(455,2)+F(1,5)*(-F(1021,2)-r),'lower edge')
        require(t>=F(457,2)+F(149,640)*(-F(1019,2)-l),'upper edge')
    l,r,b,t=BOXES[-1]
    require(b<=-F(71,2)-F(149,640)*(r-l) and t>=-F(69,2),'right edge')
    return [tuple(int(2*v) for v in row) for row in BOXES]

def check_lens(P):
    all_count=straight=0
    hits=[]
    regions=windows()
    for idx in combinations([i for i in range(len(P)) if i not in Q],3):
        cells=[square(P[i]) for i in idx]
        all_count+=1
        if not intersects(cells):continue
        straight+=1
        for j,box in enumerate(regions):
            if intersects(cells+[box]):hits.append((j,idx))
    require((all_count,straight,hits)==(30856,82,[(6,REST)]),'lens restriction')
    print('PASS secondary lens screen',all_count,'unmarked triples,',straight,'line-compatible, one survives the seven windows',hits)
    return hits

def main():
    xs=data()
    require(len(validate(xs))==5,'table import')
    require(digest(ROOT/'examples/70-32.csv')=='1023acfd20b2134154b84120c0e23dd8c026095d0f24253339812652927db92e','CSV')
    P=[(x,y) for x,y,i,j in xs]
    plans=json.loads((ROOT/'examples/corners.json').read_text())
    scores={k:inspect(P,plans[k],k) for k in ['best','same','old']}
    require(scores['old']<scores['same']<scores['best'],'monotonicity')
    check_lens(P)
    with tempfile.TemporaryDirectory() as tmp:
        progs=[build(Path(tmp),i) for i in (0,3)]
        for pts in (P,P[::-1],P[17:]+P[:17]):
            mask=sum(1<<pts.index(P[i]) for i in Q)
            ids=' '.join(str(j) for j in sorted(pts.index(P[i]) for i in REST))
            text=rust(progs,''.join(f'{x},{y}\n' for x,y in pts).encode())
            require(text.splitlines()==['maximum 4 1',f'quartet {mask}',f'window 6 {ids}','triples 30856 82'],text)
        for fault in [b'',b'1,2\n1,2',b'0,10001',b'1,x',b'\n',b'\xff',b' '*2049,
                      ''.join(f'{i},0\n' for i in range(63)).encode()]:
            rust(progs,fault,2)
        print('PASS two Rust builds, three orders, eight malformed cases per build.')
    print('The two optimizers use exact ratios. Degree displays are numerical. The lens-to-fixed reduction is a separate hand and computation check.')

if __name__=='__main__':main()
