"""All samples in the half range. Direct finite coefficients, one-bit
lifts and forward binomial terms with odd denominators. See HALF.md.
"""
from pathlib import Path
from fractions import Fraction as F
from hashlib import sha256
from math import lcm
from collections import Counter
import json,sys

HERE = Path(__file__).resolve().parent
R = HERE.parents[1] / 'receipt-archives/2026-12-22-room-a-stripes'
OUT = R / 'half-search.json'


def check(ok,why):
    if not ok:
        raise ArithmeticError(why)


def order(n):
    check(n, 'zero')
    return (n & -n).bit_length()-1


def prices(p,b):
    J = 2**(p+3)-2
    M = lcm(*range(1,J+1))
    cube = M**3
    sig = (-1)**b
    w = [0,-2*cube]+[-sig*((cube//(j*(j-1 if b else 1))) << j) for j in range(2,J+1)]
    h = sum(M//j for j in range(1,4-b))
    for i in range(4,2**(p+1)):
        s = i.bit_length()-1
        S,D = 1+b*i, i*(i-1 if b else 1)
        first = sum(x//(i-j) for j,x in enumerate(w) if j!=i)
        second = F(1,i*i)-F(2*b,(i-1)**2)
        C = 2**s*(F(h,M)-b+F(sig*D*first,S*cube)-F(sig*D*2**i,S*S)*second)
        check(C.denominator%2,'even denominator')
        mod = 2**(2**(p+1)-1-s)
        yield i,s,C.numerator*pow(C.denominator,-1,mod)%mod
        h += M//(i-b)


def root(C,z,n):
    d = order(z)
    if not C:
        return
    e = order(C)
    if e>d or (d-e)%2:
        return
    k = (d-e)//2
    A,y = C >> e, z >> d
    if (A-y)%8:
        return
    check(n-d>=3,'precision')
    v = 1
    for h in range(3,n-d):
        if (A*v*v-y) & (1 << h):
            v += 1 << (h-1)
    u = v << k
    check((C*u*u-z) % (1 << n) == 0,'lift')
    return u,d+1-k


def moment(m,k,a,i):
    # Scale the sum by 2^depth. Clear odd denominators incrementally.
    depth = order(a-i)
    mask = (1 << (2*m+depth))-1
    value,den = 0,1
    num,fact,v = 1,1,0
    for j in range(4*m+1):
        if j:
            x = k-j+1
            l,r = order(x),order(j)
            num = num*(x >> l) & mask
            fact = fact*(j >> r) & mask
            v += l-r
        d = order(a-j)
        check(v>=0 and d<=depth,'term')
        top = num << (depth+j+v-d)
        base = fact*((a-j) >> d) & mask
        value = (value*base+(-top if j%2 else top)*den) & mask
        den = den*base & mask
    check(den%2,'denominator')
    return order(value)-depth if value else None


def audit():
    lines,found = [],[]
    digest,small = sha256(),sha256()
    count = 0
    for p in range(4,9):
        start,last = max(28,1 << p),(2 << p)-1
        labels,units,offsets,addresses,passed = 0,0,0,0,0
        for b in (0,1):
            for i,s,C in prices(p,b):
                count += 1
                digest.update(f'{p} {b} {i} {C:x}\n'.encode())
                S = 1+b*i
                odd = S >> order(S)
                gap = (1 << i)-S
                for z in range(1,1 << (s-1)):
                    labels += 1
                    hit = root(C,z,last-s)
                    if not hit:
                        continue
                    units += 1
                    r,lost = hit
                    for m in range(last,start-1,-1):
                        n = m-s
                        cap = ((S*z << n)-1)//gap
                        if not cap:
                            break
                        step = 1 << (n-lost)
                        v = r%step
                        check(0<v<step and v*2!=step,'two signs')
                        valid = 0
                        for rem in (v,step-v):
                            for u in range(rem,cap+1,step):
                                check((C*u*u-z)%(1 << n)==0,'square')
                                offsets += 1
                                small.update(f'{p} {b} {i} {z} {m} {u:x}\n'.encode())
                                if u%odd:
                                    continue
                                valid += 1
                                addresses += 1
                                t = (z << n)+u
                                k = (t << m)+b
                                a = i+(u << (m+i))//S
                                check(t<=1 << (m-1) and valid==1 and 2**(p+3)-2<a<=k,'domain')
                                check((a-i)*S==u << (m+i) and (u << i)<S*t,'address')
                                pay = moment(m,k,a,i)
                                passed += pay is None
                                found.append([m,b,i,z,str(u),pay])
        c = 1 << p
        check(3*labels==4*(c-1)*(c-2),'label formula')
        lines.append([start,last,labels,labels*(last-start+1),units*(last-start+1),
                      offsets,addresses,passed])
    return dict(scope='Finite arithmetic, 28 <= m <= 511, 1 <= t <= 2^(m-1), both starts. Blocks use s=floor(log2 i).',
        columns=['start','last','labelsPerWidth','tuples','soluble','shortOffsets','whole','open'],
        table=lines, coefficients=count, coefficientDigest=digest.hexdigest(), offsetDigest=small.hexdigest(),
        addressColumns=['m','b','i','block','u','orderOrNull'], addresses=sorted(found),
        sha256={str(Path(__file__).relative_to(HERE.parents[1])):sha256(Path(__file__).read_bytes()).hexdigest()})


if __name__ == '__main__':
    data = audit()
    if sys.argv[1:] == ['--record']:
        with OUT.open('x') as f:
            f.write(json.dumps(data,indent=1)+'\n')
    elif not sys.argv[1:]:
        check(data == json.loads(OUT.read_bytes()),'changed')
    else:
        check(sys.argv[1:] == ['--probe'],'usage')
    print(data['table'],data['coefficients'])
    print(Counter((b,i,w) for m,b,i,w,u,v in data['addresses']))
    print('survivors',[x for x in data['addresses'] if x[-1] is None][:4])
