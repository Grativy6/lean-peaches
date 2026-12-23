"""Controls for FROM-EIGHT.md. Check the small prices, generate both
polynomial remainders, then evaluate the original even sums directly.
Only --record creates a receipt.
"""
from collections import defaultdict,Counter
from fractions import Fraction as F
from hashlib import sha256
from math import gcd,prod
from pathlib import Path
import json,sys

HERE=Path(__file__).resolve().parent
R=HERE.parents[1]/'receipt-archives/2026-12-22-room-a-stripes'
OUT=R/'even-check.json'


def need(ok,msg):
    if not ok:
        raise ArithmeticError(msg)


def order(n):
    need(n,'unexpected zero')
    return (n & -n).bit_length()-1


def low(x,mod):
    return x.numerator*pow(x.denominator,-1,mod)%mod


def small_prices():
    result=[]
    for i in range(4,8):
        for b in range(2):
            D,S,sign=i*(i-1 if b else 1),1+b*i,(-1)**b
            v=F(-2,i-1)-sum(F(sign*2**j,j*(j-1 if b else 1)*(i-j))
                           for j in range(2,8) if j!=i)
            q=F(1,i*i)-F(2*b,(i-1)**2)
            C=4*(sum(F(1,j) for j in range(1,i-b))-b+F(sign*D,S)*v-F(sign*D*2**i,S*S)*q)
            result.append([i,b,str(C),low(C,4)])
    need([(b,i) for i,b,x,c in result if c==1]==[(0,5),(0,7),(1,7)],'small labels')
    return result


# Bivariate polynomials, keys are the powers of L and u.
def plus(*sources):
    out=defaultdict(int)
    for src in sources:
        for k,v in src.items():
            out[k]+=v
    return {k:v for k,v in out.items() if v}


def scale(x,p):
    return {k:v*x for k,v in p.items()}


def mul(p,*others):
    for q in others:
        d=defaultdict(int)
        for (a,b),x in p.items():
            for (c,g),y in q.items():
                d[a+c,b+g]+=x*y
        p=d
    return p


def poly(i):
    def constant(x):
        return {(0,0):x}
    Z={(1,1):2**(i+2)}
    N={(1,1):4,(2,0):4}
    quad=plus(scale(F(-9,2),mul(N,N)),scale(2,mul(Z,plus(N,Z))),scale(F(-55,84),mul(N,Z)))
    Q=Z
    P=plus(constant(1),scale(2,mul(Z,plus(constant(1),scale(-1,N),Z))),mul(Z,quad))
    for j in range(i):
        P=plus(Q,scale(2,mul(P,plus(Z,scale(-1,N),constant(j-1)))))
        Q=mul(Q,plus(Z,constant(j+1)))
    A=plus(Q,scale(-1,mul(P,plus(N,scale(-1,Z),constant(1-i)))))
    T=scale(F(21,{5:1024,7:8192}[i]),A)
    need(all(v.denominator==1 for v in T.values()),'integral tail')
    return {k:v.numerator for k,v in sorted(T.items())}


def tail_text(T):
    terms=[]
    for j in sorted({d for d,v in T if d>=4}):
        prefix='' if j==4 else 'l*' if j==5 else 'l^'+str(j-4)+'*'
        row=[str(x)+('' if v==0 else '*u' if v==1 else '*u^'+str(v))
             for (d,v),x in T.items() if d==j]
        terms.append('  '+prefix+'('+' + '.join(row).replace(' + -',' - ')+')')
    return ' +\n'.join(terms)


def describe(i,T):
    text=tail_text(T)
    need(text in (HERE/'EvenTails.lean').read_text(),'polynomial mismatch')
    f,a,g,b=[T[k]//21 for k in [(2,0),(2,2),(3,1),(3,3)]]
    D=a*g-f*b
    c=gcd(gcd(D,a*f),a*a)
    y=F(-f,a)
    H=sum(x*y**(v//2) for (d,v),x in T.items() if d==4)
    target=(F(D*b,a)*y-a*H/21)/c
    gap=2**i-1
    top=(F(a*a,gap*gap)+F(D,gap)+F(a*f,65536**2))/c
    residues=[low(target,2**j) for j in range(1,17)]
    need(residues[-1]>int(top),'no contradiction')
    return dict(i=i,f=f,a=a,g=g,b=b,D=D,c=c,coefficients=len(T),uSquared=low(y,65536),
                H=low(H,65536),limit=int(top),residue=residues[-1],
                firstExclusion=next(j for j,r in enumerate(residues,1) if r>int(top)),
                numerator=[a*a//c,D//c,a*f//c])


def direct(m,i,u,T):
    # Original even allowance, not its odd neighbour.
    L=2**(m-2)
    N=4*L*(u+L)
    z=u << (m+i)
    x=z+i
    end=5*m+5+i
    need(0<(2**i-1)*u<L and end<x<=N,'outside range')
    Q=prod(z+j for j in range(i+1))
    cost=sum(order((x-j)*(j+1)) for j in range(end+1))
    d={5:1024,7:8192}[i]
    bits=4*m+8+order(d)
    mask=(1 << (bits+cost))-1
    top,bot=0,1
    for j in range(end,-1,-1):
        top,bot=((j+1)*bot-2*(N-j)*(x-j)*top)&mask,((j+1)*(x-j)*bot)&mask
    need(order(bot)==cost and order(top*Q)>=cost,'clearing')
    measured=(-21*(N+1)*(top*Q >> cost)*pow(bot >> cost,-1,1<<bits))&((1<<bits)-1)
    raw=sum(coef*L**(a-2)*u**b for (a,b),coef in T.items())
    need((measured-d*L**2*raw)%(1<<bits)==0,'recurrence')
    need((measured+d*L**2*raw)%(1<<bits)!=0,'sign mutation')
    height=order(measured)-order(Q)
    need(height<3*m+10,'survivor')
    return height


def audit():
    base=R/'half-search.json'
    extra=R/'half-extra.json'
    known={(m,i,int(u)):h for m,b,i,w,u,h in json.loads(base.read_bytes())['addresses']
           if b==0 and i in (5,7) and w==1}
    known.update({(m,i,int(u)):h for m,b,i,w,u,e,h in json.loads(extra.read_bytes())['cases']
                  if b==0 and i in (5,7) and w==1})
    need(len(known)==65 and None not in known.values(),'old tests')
    controls={(m,i,u) for m in (28,41,91,316,512,1045) for i in (5,7)
              for u in (1,2,7,(2**(m-2)-1)//(2**i-1))}
    tables={i:poly(i) for i in (5,7)}
    tests=sorted(set(known)|controls)
    stream=sha256()
    for m,i,u in tests:
        h=direct(m,i,u,tables[i])
        need(h==known.get((m,i,u),h),'earlier test')
        stream.update(f'{m} {i} {u} {h}\n'.encode())
    return dict(scope='Direct even moments and coefficient controls. The proofs cover all widths.',
        labels=small_prices(),branches=[describe(i,tables[i]) for i in (5,7)],
        earlier=len(known),total=len(tests),checkedBySample=dict(Counter(str(i) for m,i,u in tests)),
        transcript=stream.hexdigest(),
        sha256={str(f.relative_to(HERE.parents[1])):sha256(f.read_bytes()).hexdigest()
                for f in [Path(__file__),HERE/'EvenTails.lean',base,extra]})


if __name__=='__main__':
    result=audit()
    if sys.argv[1:]==['--record']:
        with OUT.open('x') as f:
            f.write(json.dumps(result,indent=2)+'\n')
    elif not sys.argv[1:]:
        need(json.loads(OUT.read_bytes())==result,'changed')
    else:
        need(sys.argv[1:]==['--probe'],'usage')
    print(result['earlier'], result['total'],result['branches'])
