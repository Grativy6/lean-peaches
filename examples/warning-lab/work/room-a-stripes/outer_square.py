"""Written second-interval test in OUTER-SQUARE.md. Compute the finite
quadratic coefficients with common denominators, lift every square root,
then test surviving addresses by an independent direct binomial reading.
Only --record creates a file. Use --probe for a read-only trial.
"""
from pathlib import Path
from fractions import Fraction
from hashlib import sha256
from math import lcm,comb
from collections import Counter
import sys,json

HERE=Path(__file__).resolve().parent
R=HERE.parents[1]/'receipt-archives/2026-12-22-room-a-stripes'
OUT=R/'outer-square.json'


def check(x,reason):
    if not x:raise ArithmeticError(reason)


def order(n):
    if not n:raise ArithmeticError('zero order')
    return (n&-n).bit_length()-1


def reduce(z,bits):
    check(z.denominator%2,'coefficient not integral at two')
    mod=1<<bits
    return z.numerator*pow(z.denominator,-1,mod)%mod


def coefficients(p,b):
    c=1<<p
    cap=8*c-2
    den=lcm(*range(1,cap+1))
    cube=den**3
    sign=(-1)**b
    weights=[0,-2*cube]+[-sign*((cube//(j*(j-1 if b else 1)))<<j) for j in range(2,cap+1)]
    harmonic=sum(den//j for j in range(1,c-b))
    for i in range(c,2*c):
        D=i*(i-1 if b else 1)
        S=i+1 if b else 1
        first=sum(w//(i-j) for j,w in enumerate(weights) if i!=j)
        second=Fraction(1,i*i)-(Fraction(2,(i-1)**2) if b else 0)
        coeff=c*(Fraction(harmonic,den)-b+Fraction(sign*D*first,S*cube)-
                 sign*Fraction(D<<i,S*S)*second)
        yield i,coeff
        harmonic+=den//(i-b)


def roots(C,n):
    layer=[0]
    modulus=1
    for d in range(1,n+1):
        layer=[x for r in layer for x in (r,r+modulus) if (C*x*x-1)%(2*modulus)==0]
        modulus*=2
        check(len(set(layer))==len(layer)<=4,'root count')
        yield d,layer


def direct(p,b,i,m,u,C):
    # The product is (a-i)*D times the short moment. Compute it by
    # a modular denominator for every term, including the special one.
    c=1<<p
    J=4*m-p+2
    size=m-3*p-10
    D=i*(i-1 if b else 1)
    S=i+1 if b else 1
    k=b+((u+(1<<(m-p)))<<m)
    z,remainder=divmod(u<<(m+i),S)
    check(not remainder and u%2 and z>(1<<(p+3)),'offset')
    a=i+z
    s=order(z)
    bound=2*m+s+order(D)
    modulus=1<<bound
    total=0
    choose=1
    for j in range(J+1):
        if j:choose=choose*(k-j+1)//j
        d=order(a-j)
        check(d==s if i==j else d<p+3,'denominator')
        rem=(z>>d)*pow((a-j)>>d,-1,modulus)%modulus
        term=(choose<<j)*rem
        total=total+term if j%2==0 else total-term
    value=total*D*(-1)**b%modulus
    initial=2*m+i-p
    check(bound>=initial+size,'precision')
    check((value-((u*u*C-1)<<initial))%(1<<(initial+size))==0,
          ('quadratic mismatch',p,b,i,m,u))
    if value==0:raise ArithmeticError(('address survives',m,b,i,k,a))
    return order(value)-s-order(D)


def audit(maxp):
    report=[]
    examples=[]
    total=Counter()
    digest=sha256()
    for p in range(4,maxp+1):
        c=1<<p
        last=2*c-1
        n=last-3*p-10
        first=max(28,c)
        check(n>=3,'width')
        for b in [0,1]:
            bins=Counter()
            local=Counter()
            for i,coef in coefficients(p,b):
                C=reduce(coef,n)
                bins[C%8]+=1
                digest.update(f'{p} {b} {i} {C:x}\n'.encode())
                S=i+1 if b else 1
                odd=S>>order(S)
                if i in [c,c+1,c+3,c+c//2+1,2*c-1] and p<=7:
                    for u in [odd,3*odd]:
                        direct(p,b,i,last,u,C)
                        total['controls']+=1
                for bits,layer in roots(C,n):
                    m=bits+3*p+10
                    if m<first:continue
                    local['triples']+=1
                    B=1<<(m-p)
                    maximum=(B*S-1)//((1<<i)-S)
                    if maximum<=0:continue
                    local['smallEnough']+=1
                    found=0
                    for low in layer:
                        for u in range(low,maximum+1,1<<bits):
                            if u%odd:continue
                            found+=1
                            local['actualAddresses']+=1
                            value=direct(p,b,i,m,u,C)
                            check(value<2*m,'low moment')
                            row=[p,b,i,m,u,value]
                            examples.append(row)
                            digest.update((str(row)+'\n').encode())
                    if p>=5:check(found<=1,'unique positive short root')
            report.append(dict(p=p,b=b,first=first,last=last,bins=[bins[i] for i in range(8)],
                               **local))
            total.update(local)
    return dict(scope='Finite second-interval control, conditional on the written coefficient reduction. Independent of the Lean bounds.',
                through=(1<<(maxp+1))-1,table=report,totals=dict(total),
                exampleColumns=['p','b','i','m','u','momentOrder'],examples=examples,
                transcript=digest.hexdigest(),sha256={str(Path(__file__).relative_to(HERE.parents[1])):
                                                    sha256(Path(__file__).read_bytes()).hexdigest()})


if __name__=='__main__':
    data=audit(7 if sys.argv[1:]==['--short'] else 8)
    check(json.loads(json.dumps(data))==data,'format')
    if sys.argv[1:]==['--record']:
        with OUT.open('x') as f:f.write(json.dumps(data,indent=2)+'\n')
    elif not sys.argv[1:]:check(json.loads(OUT.read_bytes())==data,'receipt changed')
    else:check(sys.argv[1:] in [['--probe'],['--short']],'usage')
    print(data['through'],data['totals'],data['examples'])
