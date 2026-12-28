"""Recover clearances, check incidence and measure the short arc independently."""
from crosscheck import ROOT,require,data,validate,digest,joint
from fractions import Fraction as F
from tempfile import TemporaryDirectory
from pathlib import Path
import math,json,hashlib,subprocess
from decimal import Decimal as Dec,localcontext
Q=(11,2,22,57)
B=(56,54,61)

def build(d,level):
    out=d/('arms'+str(level))
    subprocess.run(['rustc','--edition=2021','-Dwarnings','-C','overflow-checks=true',
                    '-C','opt-level='+str(level),str(ROOT/'arms.rs'),'-o',out],timeout=60,check=True)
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

def curve(x,y):
    return 290*x*x-1623*x*y-245*y*y-198825*x+274110*y-131857839

def read(p):
    x,y=p
    u=2*x-2*y+687
    a=141336-296*x-1282*y
    if curve(*p)!=0 or u<=0 or not 899*u<=1396*a<=1396*u:return None
    return F(u-a,2*u)

def test(P):
    # Work in exact grid units. Only text approximations use floating point.
    start=joint(F(0))
    finish=joint(F(1))
    dx,dy=finish[0]-start[0],finish[1]-start[1]
    chord2=dx*dx+dy*dy
    def depth2(p):return area(start,finish,p)**2/chord2
    def hit(x,y,scale):
        return {i for i,(a,b) in enumerate(P) if abs(x*a+y*b-scale[0])<=scale[1]}
    last=None
    with TemporaryDirectory() as tmp:
        programs=[build(Path(tmp),i) for i in [0,3]]
        raw=''.join(f'{x},{y}\n' for x,y in P).encode()
        text=both(programs,raw)
        rows=text.splitlines()
        require(len(rows)==1001,'samples')
        for step,line in enumerate(rows):
            j,a,b,g=map(int,line.split())
            require(step==j and g>0 and math.gcd(a,b,g)==1,'scale')
            r=F(j,1000)
            p=x,y=F(a,g),F(b,g)
            require(p==joint(r),'independent joint')
            require(read(p)==r*F(497,2792),'round trip')
            u=580*x-1623*y-198825
            v=2918329*y+163709175
            require(2918329*u*u-v*v==534938164808790960 and u>0,'normal form')
            require(curve(x+F(1,10**11),y)!=0,'horizontal perturbation')
            require(depth2(p)<F(1,8997**2),'upper bound')
            if step==500:require(depth2(p)>F(1,8998**2),'witness')
            if step not in (0,1000):require(area(start,finish,p)>0,'strictly bowed')
            if last:require(last[0]<x and last[1]<y,'sample order')
            last=p
            # Read all 62 intervals from lines through each true pivot.
            for (mx,my),ids in [((F(-379,2),F(154)),Q),((F(437),F(-539)),B)]:
                m=y-my;n=mx-x
                w=1-2*read(p)
                found=hit(m,n,(m*x+n*y,w*(abs(m)+abs(n))/2))
                require(found==set(ids),'support hits')
            if j in (0,500,1000):print('step',j,'center',str(x),str(y),'clearance',read(p))
        print('PASS two builds, 1001 exact joints, inverse widths, positive branch and both hit sets. Output SHA256',hashlib.sha256(text.encode()).hexdigest())
        for invalid in [b'',b'1,2\n1,2',b'0,10001',b'1,x',b'\n',b'\xff',b' '*2049,
                       raw+b'999,1000\n',raw.replace(b'-510,228',b'-511,228')]:
            both(programs,invalid,2)
    for bad in [(F(-379,2),F(154)),(F(437),F(-539)),(F(-891,4),F(483,4)),joint(F(-1,1000)),joint(F(1001,1000))]:
        require(curve(*bad)==0 and read(bad) is None,'conic vs arc')
    require(read((F(0),F(0))) is None,'not on conic')
    previous=json.loads((ROOT/'examples/corners.json').read_bytes())['best']
    later=json.loads((ROOT/'examples/five.json').read_bytes())
    for record,point in [(previous,start),(later,finish)]:
        require(tuple(F(int(a),int(record['D'])) for a in record['hinge'])==point,'previous endpoint')
    mid=depth2(joint(F(1,2)))
    require(depth2(joint(F(500059,10**6)))>mid,'later point')
    require(depth2(joint(F(5002,10000)))<mid,'passed the peak')
    print('PASS previous endpoints, five extra conic points excluded, origin excluded, nine invalid inputs per Rust build')
    print('chord %.13g  midpoint distance %.13g'%(math.sqrt(chord2),math.sqrt(mid)))
    # Scalar r is the fraction of maximum clearance. A = N(1)*1396^2, B = N(899/1396)*1396^2.
    A=339815*1396**2
    C=661926281058
    require(A>C>0 and math.isqrt(A*C)**2!=A*C,'nonrational peak')
    def side(r):return A*(1-r)**2-C*r**2
    require(side(F(5000586460922,10**13))>0>side(F(5000586460923,10**13)),'root enclosure')
    with localcontext() as ctx:
        ctx.prec=56
        r=Dec(A).sqrt()/(Dec(A).sqrt()+Dec(C).sqrt())
        size=Dec(74065550719**2+181074119525**2).sqrt()
        h=Dec(333987753288*497**2)/(2*size*(Dec(948541321)+2*Dec(339815*C).sqrt()))
        require(Dec(1)/8998<h<Dec(1)/8997,'display')
        print(f'Numerical peak at {r*100:.11f}% of travel in the clearance control, c = {r*497/2792:.14f}')
        print(f'Peak depth {h:.17f} grid units. Difference from halfway {h-(Dec(mid.numerator)/mid.denominator).sqrt():.9g}')
if __name__=='__main__':
    rows=data()
    validate(rows)
    require(digest(ROOT/'examples/70-32.csv')=='1023acfd20b2134154b84120c0e23dd8c026095d0f24253339812652927db92e','CSV')
    test([p[:2] for p in rows])
