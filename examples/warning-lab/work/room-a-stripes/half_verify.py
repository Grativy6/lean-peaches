"""A second full search for the half range in HALF.md.
Use partial fractions, the separate Newton lift in band_verify.py,
all four odd roots and a division-free backwards moment.
"""
from fractions import Fraction as F
from pathlib import Path
from hashlib import sha256
from band_verify import roots, val
import json,sys

HERE = Path(__file__).resolve().parent
R = HERE.parents[1]/'receipt-archives/2026-12-22-room-a-stripes'
SEARCH = R/'half-search.json'
EXTRA = R/'half-extra.json'
OUT = R/'half-verified.json'


def check(ok,msg):
    if not ok:
        raise ArithmeticError(msg)


def prices(p):
    J = 2**(p+3)-2
    U = [F(0)]
    for l in range(1,J+1):
        U.append(U[-1]+F(2**l,l))
    H = A = F(0)
    for i in range(1,2**(p+1)):
        if i>=4:
            s = i.bit_length()-1
            tail = 2**i*U[J-i]
            a = 2**s*(H-A-U[J]+tail)
            delta = 2*i*U[J-1]-(i-1)*U[J]-tail
            b = 2**s*(H-1-(A-1+delta)/(i+1)+F(2**i,(i+1)**2))
            yield i,s,a,b
        H += F(1,i)
        A = 2*A+F(2,i)


def backwards(k,a,m,e):
    # Evaluate R_j = 1/(a-j) - 2(k-j)/(j+1) R_{j+1}.
    top = 4*m+e
    order = sum(val((a-j)*(j+1)) for j in range(top+1))
    mask = 2**(order+2*m+e)-1
    P,Q = 0,1
    for j in range(top,-1,-1):
        P,Q = ((j+1)*Q-2*(k-j)*(a-j)*P)&mask, (j+1)*(a-j)*Q&mask
    check(val(Q)==order, 'precision')
    return val(P)-order if P else None


def search():
    codes,short,found,extra,table = {},[],[],[],[]
    for p in range(4,9):
        first,last = max(28,2**p),2**(p+1)-1
        labels = soluble = 0
        before = len(short),len(found),len(extra)
        for i,s,*terms in prices(p):
            for b,C in enumerate(terms):
                check(C.denominator%2, 'coefficient')
                modulus = 2**(last-s)
                codes[p,b,i] = C.numerator*pow(C.denominator,-1,modulus)%modulus
                S = i+1 if b else 1
                gap = 2**i-S
                for w in range(1,2**(s-1)):
                    labels += 1
                    hit = roots(C,w,last-s)
                    if hit is None:
                        continue
                    x,r,d = hit
                    soluble += 1
                    for m in range(last,first-1,-1):
                        n = m-s
                        limit = w*S*(1 << n)
                        if gap>=limit:
                            break
                        half = 1 << (n-d-1)
                        y = x%half
                        for v in (y,half-y,half+y,2*half-y):
                            u = v << r
                            while u*gap<limit:
                                check((C.numerator*u*u-w*C.denominator)%(1 << n)==0,'square')
                                short.append((p,b,i,w,-m,u))
                                change,rem = divmod(u << (m+i),S)
                                if not rem:
                                    t = w*2**n+u
                                    a,k = i+change,b+t*2**m
                                    check(2**(p+3)-2<a<=k and t<=2**(m-1),'scope')
                                    order = backwards(k,a,m,0)
                                    item = [m,b,i,w,str(u)]
                                    found.append(item+[order])
                                    if order is None:
                                        for e in range(1,m+1):
                                            order = backwards(k,a,m,e)
                                            if order is not None:
                                                extra.append(item+[e,order])
                                                break
                                        else:
                                            extra.append(item+[None,None])
                                u += 2*half << r
        table.append([first,last,labels,labels*(last-first+1),soluble*(last-first+1),
                      len(short)-before[0],len(found)-before[1],len(extra)-before[2]])
    stream,steps = sha256(),sha256()
    for (p,b,i),code in sorted(codes.items()):
        stream.update(f'{p} {b} {i} {code:x}\n'.encode())
    check(len(short)==len(set(row[:-1] for row in short)),'sort order in digest')
    for p,b,i,w,neg,u in sorted(short):
        steps.update(f'{p} {b} {i} {w} {-neg} {u:x}\n'.encode())
    # Read the other search only for the final comparison.
    base = json.loads(SEARCH.read_bytes())
    more = json.loads(EXTRA.read_bytes())
    check(base['table']==table and base['coefficients']==len(codes),'table')
    check(base['coefficientDigest']==stream.hexdigest() and base['offsetDigest']==steps.hexdigest(),'digests')
    check(base['addresses']==sorted(found),'addresses')
    check(more['cases']==sorted(extra),'extended')
    ladder=[len(extra)]
    for j in range(1,1+max(e[-2] or 0 for e in extra)):
        ladder.append(sum(e[-2] is None or e[-2]>j for e in extra))
    return dict(scope='28..511, all t through 2^(m-1), b in {0,1}. Backwards check after SampleAudit.',
        count=len(codes), coefficientDigest=stream.hexdigest(), offsetDigest=steps.hexdigest(),
        tuples=sum(row[3] for row in table), soluble=sum(row[4] for row in table),
        short=len(short), whole=len(found), stillPossibleAfterE=ladder,
        longest=[c for c in extra if c[-2]==len(ladder)-1],
        sha256={str(f.relative_to(HERE.parents[1])):sha256(f.read_bytes()).hexdigest()
                for f in [Path(__file__),HERE/'band_verify.py',SEARCH,EXTRA]})


if __name__=='__main__':
    data=search()
    if sys.argv[1:]==['--record']:
        with OUT.open('x') as f:
            f.write(json.dumps(data,indent=2)+'\n')
    elif not sys.argv[1:]:
        check(json.loads(OUT.read_bytes())==data,'changed')
    else:
        check(sys.argv[1:]==['--probe'],'usage')
    print({k:v for k,v in data.items() if k not in ('sha256','coefficientDigest','offsetDigest')})
