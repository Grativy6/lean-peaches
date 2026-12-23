"""A direct check on the fourth-order coefficient and final contradiction.
Only --record writes. The general result is proved in Lean.
"""
from fractions import Fraction as F
from hashlib import sha256
from math import prod
from pathlib import Path
import json,sys

HERE=Path(__file__).resolve().parent
R=HERE.parents[1]/'receipt-archives/2026-12-22-room-a-stripes'
OUT=R/'fourth-check.json'
BUDGET=65536


def require(condition,message):
    if not condition:
        raise ArithmeticError(message)


def v(n):
    require(n,'zero')
    return (n&-n).bit_length()-1


def low(f,bits):
    require(f.denominator%2,'not integral at two')
    return f.numerator*pow(f.denominator,-1,2**bits)%2**bits


def coefficient():
    # Compute the rational constants independently before reading the examples.
    inv=sum(F(1,(2*j+1)**2) for j in range(64))/64
    slope=sum(F(2**j,j**3*(j-1)) for j in range(2,65))
    correction=low(32-8*inv+2*64*(4+64)-4*64*slope,10)
    require((low(inv,7),low(256*slope,10),correction)==(13,704,760),'average')
    U=-F(15,449)
    fourth=-77+161754*U+(104570640-14400*correction)*U**2
    target=F(678226*35126,449)*U-449*fourth
    cap=(30*339113+201601)//225
    require(cap==46111 and 225*6735 < (225*(cap+1)-30*339113-201601)*2**32,'cap')
    residues=[low(target,j) for j in range(1,17)]
    counts=[(cap-r)//(1<<j)+int(r!=0) if r<=cap else 0
            for j,r in enumerate(residues,1)]
    require(counts[-2:]==[1,0] and residues[-2:]==[21583,54351],'last digit')
    return dict(inverseAverage=low(inv,7),scaledSlope=low(256*slope,10),
                correction=correction,offsetSquared=low(U,16),quartic=low(fourth,16),
                bound=cap,residues=residues,counts=counts)


def direct(m,u,corr):
    # Backwards evaluate the original sum. The denominator has a known
    # power of two. Remove it only after multiplying by Q_7.
    L=2**(m-2)
    k=1+(L+u)*2**m
    z=64*L*u
    a=z+7
    last=5*m+12
    require(0<15*u<L and u%2 and a<=k and a>last,'input')
    Q=prod(z+j for j in range(8))
    cost=sum(v((a-j)*(j+1)) for j in range(last+1))
    bits=4*m+20
    mask=(1 << (bits+cost))-1
    P,D=0,1
    for j in range(last,-1,-1):
        P,D=((j+1)*D-2*(k-j)*(a-j)*P)&mask, ((j+1)*(a-j)*D)&mask
    require(v(D)==cost and v(Q)==m+8 and v(P*Q)>=cost,'scale')
    value=((P*Q >> cost)*pow(D >> cost,-1,1<<bits)) & ((1<<bits)-1)
    scale=4096*L**2
    line=15+449*u*u+L*u*(2684+35126*u*u)
    measured,rest=divmod(value-scale*line,scale*L**2)
    require(not rest,'lower coefficients')
    measured%=BUDGET
    predict=lambda r:(-77+161754*u**2+(104570640-14400*r)*u**4)%BUDGET
    require(measured==predict(corr) and measured!=predict(corr-1),'fourth term')
    order=v(value)-m-8
    require(order<3*m+12,'high reading')
    return [m,str(u),measured,order,3*m+12]


def run():
    coeff=coefficient()
    cases={(m,u) for m in (28,30,41,79,316) for u in (1,7,391,2**(m-6)-1)}
    sources=[R/'half-seven.json',R/'seven-replay.json']
    rows=json.loads(sources[0].read_bytes())['rows']+[json.loads(sources[1].read_bytes())['fullCase']]
    cases.update((r['m'],int(r['offset'])) for r in rows)
    result=[direct(m,u,coeff['correction']) for m,u in sorted(cases)]
    require(len(result)==25,'controls')
    for row in rows:
        exact=next(c for c in result if c[:2]==[row['m'],row['offset']])
        require(exact[3]==row['achieved'],'observed order')
    return dict(scope='25 finite checks against the short sum at 3m+12. One-unit error in 760 detected in every case.',
                constants=coeff,columns=['m','u','quarticAtU','sumOrder','requiredOrder'],examples=result,
                sha256={str(f.relative_to(HERE.parents[1])):sha256(f.read_bytes()).hexdigest()
                        for f in [Path(__file__),*sources]})


if __name__=='__main__':
    data=run()
    if sys.argv[1:]==['--record']:
        with OUT.open('x') as f:
            f.write(json.dumps(data,indent=2)+'\n')
    elif not sys.argv[1:]:
        require(data==json.loads(OUT.read_bytes()),'changed')
    else:
        require(sys.argv[1:]==['--probe'],'usage')
    print(len(data['examples']),data['constants'])
