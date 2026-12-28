"""Test every possible trace in the broad band of SQUARE-LAW.md.

Compute the exact C by the defining sum, then lift a unit square
one bit at a time. No root enumeration or forest assumption.
Run with --probe to inspect, --record once, no flags to verify.
"""
from fractions import Fraction as F
from hashlib import sha256
from math import lcm
from pathlib import Path
import json
import sys

HERE = Path(__file__).resolve().parent
R = HERE.parents[1] / 'receipt-archives/2026-12-22-room-a-stripes'
OLD = R / 'outer-square.json'
OUT = R / 'band-check.json'


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


def order(x):
    require(x, 'order of zero')
    return (x & -x).bit_length()-1


def coefficients(p, q, b):
    # Common multiple for j, j-1 and (i-j). Strip i from the sum.
    c = 1 << p
    top = 8*c - 2
    low = 1 << q
    M = lcm(*range(1, top+1))
    cube = M**3
    sign = (-1)**b
    weights = [0, -2*cube] + [
        -sign*((cube//(j*(j-1 if b else 1))) << j) for j in range(2, top+1)]
    harmonic = sum(M//j for j in range(1, low-b))
    for i in range(low, 2*c):
        S, D = 1+b*i, i*(i-1 if b else 1)
        first = sum(w//(i-j) for j,w in enumerate(weights) if i != j)
        second = F(1, i*i) - F(2*b, (i-1)**2)
        coeff = c*(F(harmonic, M)-b + F(sign*D*first, S*cube)
                   - sign*F(D << i, S*S)*second)
        require(coeff.denominator % 2, 'coefficient denominator')
        mod = 1 << (2*c-1-p)
        yield i, coeff.numerator*pow(coeff.denominator, -1, mod) % mod
        harmonic += M//(i-b)


def lift(C, z, n):
    # u = 2^r x, x odd. Divide by the exact power of two in z.
    d = order(z)
    require(d+3 <= n, 'unit precision')
    if not C or order(C) > d or (d-order(C)) % 2:
        return
    r = (d-order(C))//2
    A, y = C >> order(C), z >> d
    if (A-y) % 8:
        return
    x = 1
    for j in range(3, n-d):
        if ((A*x*x-y) >> j) & 1:
            x += 1 << (j-1)
    u = x << r
    require((C*u*u-z) % (1 << n) == 0 and x % 4 == 1, 'square lift')
    return u, d+1-r


def moment(p, q, b, i, m, z, u):
    S = 1+b*i
    t = (z << (m-p)) + u
    k = b+(t << m)
    x, rem = divmod(u << (m+i), S)
    a = i+x
    require(not rem and 8*(1 << p)-2 < a <= k and (u << i) < S*t, 'address')
    s = order(x)
    mod = 1 << (2*m+s)
    value, choose = 0, 1
    for j in range(4*m-q+3):
        if j:
            choose = choose*(k-j+1)//j
        d = order(a-j)
        require(d <= s, 'denominator')
        term = (choose << (s-d+j))*pow((a-j) >> d, -1, mod)
        value = (value-term if j % 2 else value+term) % mod
    return None if not value else order(value)-s


def audit():
    transcript = sha256()
    codes, panel, offsets, survivors = {}, [], [], []
    for p in range(4, 9):
        c, q = 1 << p, 4
        low, K = 1 << q, 2*c >> q
        start, stop = max(c, 28), 2*c
        require(2*p <= low <= c and q <= p, 'scope')
        # Each column counts tuples (m,b,i,z), in increasing strength.
        total = unit = small = integral = open_count = 0
        for b in [0, 1]:
            for i, C in coefficients(p, q, b):
                codes[p,b,i] = C
                transcript.update(f'{p} {b} {i} {C:x}\n'.encode())
                S = 1+b*i
                odd = S >> order(S)
                denom = (1 << i)-S
                for z in range(1, K):
                    total += stop-start
                    root = lift(C, z, stop-1-p)
                    if root is None:
                        continue
                    unit += stop-start
                    r, lost = root
                    for m in range(start, stop):
                        n = m-p
                        limit = ((S*z << n)-1)//denom
                        if not limit:
                            continue
                        step = 1 << (n-lost)
                        require(2*limit < step and limit < 1 << (m+2-low), 'length')
                        x = r & (step-1)
                        u = min(x, step-x)
                        if u > limit:
                            continue
                        require(u and (C*u*u-z) % (1 << n) == 0, 'reduction')
                        small += 1
                        offsets.append([p,b,i,z,m,str(u)])
                        if u % odd:
                            continue
                        integral += 1
                        require((z << n)+u <= 1 << (m-q+1), 'end')
                        v = moment(p,q,b,i,m,z,u)
                        open_count += v is None
                        survivors.append([p,b,i,z,m,str(u),v])
        require(total == 2*(stop-start)*(2*c-low)*(K-1), 'coverage')
        panel.append([p,start,stop-1,K,total,unit,small,integral,open_count])
    prior = json.loads(OLD.read_bytes())
    earlier = []
    for p,b,i,m,u,h in prior['examples']:
        n = m-p
        residue = (codes[p,b,i]*u*u-1) % (1 << n)
        v = order(residue) if residue else n
        require(m-3*p-10 <= v, 'old test')
        earlier.append([p,b,i,m,u,v,n,h])
    require(len(earlier) == prior['totals']['actualAddresses'], 'old cases')
    return dict(scope='m=28..511, q=4, b=0 or 1, 1 <= t <= 2^(m-3). Finite arithmetic after Trace.sharp.',
                columns=['p','first','last','blocks','tuples','squareSoluble','small','address','open'],
                table=panel, coefficients=len(codes), digest=transcript.hexdigest(),
                offsetColumns=['p','b','i','z','m','u'], offsets=offsets,
                addressColumns=['p','b','i','z','m','u','shortOrderOrNull'],
                addresses=survivors, priorColumns=['p','b','i','m','u','orderCappedAtN','n','shortOrder'],
                prior=earlier, sha256={str(f.relative_to(HERE.parents[1])):sha256(f.read_bytes()).hexdigest()
                                      for f in [Path(__file__),OLD]})


if __name__ == '__main__':
    report = audit()
    if sys.argv[1:] == ['--record']:
        with OUT.open('x') as f:
            f.write(json.dumps(report, indent=2)+'\n')
    elif not sys.argv[1:]:
        require(json.loads(OUT.read_bytes()) == report, 'changed')
    else:
        require(sys.argv[1:] == ['--probe'], 'usage')
    print(report['table'])
    print('addresses', len(report['addresses']), report['addresses'][:4])
    print('prior passing', sum(r[5] == r[6] for r in report['prior']))
