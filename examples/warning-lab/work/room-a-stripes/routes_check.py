"""Independent arithmetic controls for FROM-SIXTEEN.md.
Recover the polynomial layers by finite differences. Test the resulting
prices directly on the original binomial sums and all prior survivors.
"""
from fractions import Fraction as F
from hashlib import sha256
from math import comb,factorial,prod,gcd
from pathlib import Path
import re,json,sys

HERE=Path(__file__).resolve().parent
R=HERE.parents[1]/'receipt-archives/2026-12-22-room-a-stripes'
OUT=R/'routes-check.json'
SOURCE=HERE/'RouteTable.lean'
BASE=R/'half-search.json'
COLS='b i w r q fac extra d bits scale f a g k h0 h2 h4 c A B C bound square residue root'.split()


def require(x,reason):
    if not x:
        raise ArithmeticError(reason)


def low(x,n):
    return x.numerator*pow(x.denominator,-1,2**n)%2**n


def v2(x):
    require(x!=0,'zero order')
    return (x & -x).bit_length()-1


def constants():
    # Find the antidifference of sum_{j=0}^29 (-2x)^j (j+1).
    P={}
    for j in range(29,-1,-1):
        P[j+1]=(F((j+1)*(-2)**j)-sum(v*comb(i,j) for i,v in P.items()))/(j+1)
    require(all((v*15015).denominator==1 for v in P.values()),'denominators')
    slope=sum(F(2**j,j**3*(j-1)) for j in range(2,85))
    return low(P[1],29), low(4*slope,22)


def records():
    rows=re.findall(r'def r\d+_\d : Route :=\s*⟨([^⟩]*)⟩',SOURCE.read_text())
    ans=[]
    for raw in rows:
        a=[int(x.strip()) for x in raw.split(',')]
        require(len(a)==len(COLS),'field count')
        ans.append(dict(zip(COLS,a)))
    return ans


def table8():
    rows=[]
    for b in (0,1):
        for i in range(8,16):
            S,D,sg=1+b*i,i*(i-1 if b else 1),(-1)**b
            vel=F(-2,i-1)-sum(F(sg*2**j,j*(j-1 if b else 1)*(i-j)) for j in range(2,16) if j!=i)
            corr=F(1,i*i)-F(2*b,(i-1)**2)
            C=8*(sum(F(1,j) for j in range(1,i-b))-b+F(sg*D,S)*vel-F(sg*D*2**i,S*S)*corr)
            rows.append([b,i,low(C,3)])
    return rows


def value(p,L,v,avg,slope):
    i=p['i']
    Z=(8 << p['q'])*L*v
    N=8*L*(p['w']*L+p['r']*v)
    change=(2-F(avg,2))*N*N+2*Z*(N+Z)-F(slope,4)*Z*N
    P=1+2*Z*(1-N+Z)+Z*change
    Q=Z
    for j in range(i):
        P,Q=Q+2*(Z+j-N-1)*P,(Z+j+1)*Q
    return P if p['b']==1 else Q-(N+1-Z-i)*P


def interpolate(p,v,avg,slope):
    # Degree in L at most 2i+7. Reconstruct coefficients through degree
    # four by Newton interpolation at distinct ordinary integers.
    height=2*p['i']+7
    vals=[value(p,j,v,avg,slope) for j in range(height+1)]
    terms=[F(0)]*5
    basis=[1,0,0,0,0]
    for j in range(height+1):
        for k in range(5):
            terms[k]+=F(vals[0]*basis[k],factorial(j))
        basis=[(basis[k-1] if k else 0)-j*basis[k] for k in range(5)]
        vals=[y-x for x,y in zip(vals,vals[1:])]
    f,a,g,b,h0,h2,h4=(p[k] for k in ['f','a','g','k','h0','h2','h4'])
    d,O=1 << p['d'],p['scale']
    expect=[0,0,d*O*(f+a*v**2),d*O*v*(g+b*v**2),d*(h0+h2*v**2+h4*v**4)]
    require(terms==expect,('coefficient recovery',p['i'],p['b'],v))


def verify(p,avg,slope):
    b,i,w,q,r=(p[k] for k in ['b','i','w','q','r'])
    gap=2**q-r
    require(1+b*i==r*2**(i-q) and r%2 and gap>2*w,'normalization')
    for v in (0,1,2,3,-1):
        interpolate(p,v,avg,slope)
    f,a,g,k,c=(p[z] for z in ['f','a','g','k','c'])
    D=a*g-f*k
    require((p['A']*c,p['B']*c,p['C']*c)==(a*a,D,a*f),'quotient')
    cap=F(p['A']*w*w,gap**2)+F(p['B']*w,gap)+F(p['C'],2**120)
    require(int(cap)==p['bound'],'bound')
    root2=F(-f,a)
    H=p['h0']+p['h2']*root2+p['h4']*root2**2
    residue=(F(D*k,a)*root2-F(a,p['scale'])*H)/c
    require(low(root2,p['bits'])==p['square'] and low(residue,p['bits'])==p['residue']>p['bound'],'residue')
    # Build the small roots from scratch by extending all branches.
    layer=[0]
    passed=[]
    for j in range(1,77):
        layer=[x for y in layer for x in (y,y+2**(j-1)) if (f+a*x*x)%2**j==0]
        if j<25:
            continue
        require(len(layer)==4 and p['root']%2**j in layer,'root representative')
        L=1<<j
        for x in layer:
            if x*gap>=w*L:
                continue
            passed.append(j+3)
            require((f+a*x*x+L*x*(g+k*x*x))%(L*L)!=0,'linear correction')
    return dict(start=b,sample=i,block=w,firstSquarePasses=passed,bits=p['bits'],
                limit=str(p['bound']),remainder=str(p['residue']))


def direct(p,m,v):
    L=1 << (m-3)
    b,i,w,q,r=(p[k] for k in ['b','i','w','q','r'])
    Z=(8 << q)*L*v
    N=8*L*(w*L+r*v)
    a,k=Z+i,N+b
    end=7*m+i
    require(0<v*(2**q-r)<w*L and end<a<=k,'address')
    Q=prod(Z+j for j in range(i+1))
    extra=p['bits'] if m>=80 else 0
    H=4*(m-3)+p['d']+extra
    cost=sum(v2((j+1)*(a-j)) for j in range(end+1))
    mask=(1 << (H+cost))-1
    top,bot=0,1
    for j in range(end,-1,-1):
        top,bot=((j+1)*bot-2*(k-j)*(a-j)*top)&mask,(j+1)*(a-j)*bot&mask
    require(v2(bot)==cost and v2(top*Q)>=cost,'denominator')
    observed=((1 if b else -(N+1))*(top*Q >> cost)*pow(bot >> cost,-1,1<<H))&((1<<H)-1)
    layer=p['h0']+p['h2']*v*v+p['h4']*v**4
    want=(1 << p['d'])*L**2*(p['scale']*(p['f']+p['a']*v*v+L*v*(p['g']+p['k']*v*v))+L*L*layer)
    require(observed==want%(1<<H) and observed,'exact comparison')
    return v2(observed)-v2(Q)


def audit():
    avg,slope=constants()
    data=records()
    got={(p['b'],p['i'],p['w']):p for p in data}
    small=table8()
    require(len(data)==len(got)==8 and set(got)=={(b,i,w) for b,i,w in small if 0<w<4},'table')
    controls=[verify(p,avg,slope) for p in data]
    earlier=[]
    for m,b,i,w,u,h in json.loads(BASE.read_bytes())['addresses']:
        if 8<=i<16:
            p=got[b,i,w]
            x,left=divmod(int(u),p['r'])
            require(left==0 and h is not None,'prior')
            earlier.append((m,b,i,w,x,h))
    tests=[]
    for p in data:
        for m in (28,79,80,91,316,512):
            cap=(p['w']*(1 << (m-3))-1)//((1 << p['q'])-p['r'])
            for v in (1,2,cap):
                tests.append((m,p['b'],p['i'],p['w'],v,None))
    stream=sha256()
    for m,b,i,w,v,expect in earlier+tests:
        h=direct(got[b,i,w],m,v)
        require(expect is None or h==expect,'earlier order')
        stream.update(f'{m} {b} {i} {w} {v} {h}\n'.encode())
    return dict(scope='Independent finite controls for all eight groups, after the original root implication.',
        average=avg,slope=slope,table=small,controls=controls,earlier=len(earlier),additional=len(tests),
        transcript=stream.hexdigest(),sha256={str(f.relative_to(HERE.parents[1])):sha256(f.read_bytes()).hexdigest()
                  for f in [Path(__file__),SOURCE,BASE]})


if __name__=='__main__':
    result=audit()
    if sys.argv[1:]==['--record']:
        with OUT.open('x') as f:
            f.write(json.dumps(result,indent=2)+'\n')
    elif not sys.argv[1:]:
        require(json.loads(OUT.read_bytes())==result,'changed')
    else:
        require(sys.argv[1:]==['--probe'],'usage')
    print(result['average'],result['slope'],result['earlier'],result['additional'])
    print([(x['sample'],x['start'],x['firstSquarePasses']) for x in result['controls']])
