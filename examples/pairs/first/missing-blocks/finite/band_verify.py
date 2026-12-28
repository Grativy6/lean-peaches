"""Independent arithmetic for band_check.py. Use harmonic recurrences,
Newton lifting, four odd residues at every width and a backwards fraction
for the short moment. Only --record writes to the archive.
"""
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
import json
import sys

HERE = Path(__file__).resolve().parent
R = HERE.parents[1] / 'receipt-archives/2026-12-22-room-a-stripes'
FIRST = R / 'band-check.json'
OUT = R / 'band-verified.json'


def check(ok, message):
    if not ok:
        raise ArithmeticError(message)


def val(u):
    check(u != 0, 'zero')
    return (abs(u) & -abs(u)).bit_length()-1


def both(p):
    # Partial fractions as in OUTER-SQUARE.md.
    c = 2**p
    top = 8*c-2
    sums = [Fraction(0)]
    for j in range(1, top+1):
        sums.append(sums[-1]+Fraction(2**j, j))
    h = a = Fraction(0)
    for i in range(1, 2*c):
        if i >= 16:
            tail = 2**i*sums[top-i]
            first = c*(h-a-sums[top]+tail)
            change = 2*i*sums[top-1]-(i-1)*sums[top]-tail
            second = c*(h-1-(a-1+change)/(i+1)+Fraction(2**i, (i+1)**2))
            yield i, first, second
        h += Fraction(1, i)
        a = 2*a + Fraction(2, i)


def roots(term, z, bits):
    # Solve for the odd part x of u directly, using rational C.
    d = val(z)
    if not term:
        return
    h = val(term.numerator)
    r, odd = divmod(d-h, 2)
    if r < 0 or odd:
        return
    n = bits-d
    mod = 2**(n+1)
    y = (z//2**d)*term.denominator*pow(term.numerator//2**h, -1, mod) % mod
    if y % 8 != 1:
        return
    x = 1
    j = 3
    while j < n:
        # (x + y/x)/2. An input good through j is good through
        # at least 2*j-2 bits after this step.
        x = ((x + y*pow(x, -1, mod)) % mod)//2
        j = min(2*j-2, n)
        check((x*x-y) % (1 << j) == 0, 'Newton')
    return x, r, d


def backwards(b, i, z, m, u):
    # R_j = 1/(a-j) - 2(k-j)/(j+1) R_(j+1), R_(J+1) = 0.
    # No modular division. Calculate numerator and denominator to the
    # exact precision required to distinguish order < 2m.
    k = b + 2**m*(z*2**(m-(m.bit_length()-1))+u)
    a, rem = divmod(u*2**(m+i), 1+b*i)
    a += i
    J = 4*m-2
    check(rem == 0 and J < a <= k, 'address')
    cost = sum(val((j+1)*(a-j)) for j in range(J+1))
    mod = 2**(cost+2*m)
    num, den = 0, 1
    for j in range(J, -1, -1):
        num, den = (((j+1)*den-2*(k-j)*(a-j)*num) % mod,
                    (j+1)*(a-j)*den % mod)
    check(val(den) == cost, 'fraction precision')
    return None if not num else val(num)-cost


def verify():
    codes, panel, small, readings = {}, [], [], []
    for p in range(4, 9):
        first, last = max(28, 2**p), 2**(p+1)-1
        rows = last-first+1
        count = 2**(p-3)
        total = soluble = 0
        start, tests = len(small), len(readings)
        for i, even, odd in both(p):
            for b, C in enumerate((even, odd)):
                check(C.denominator % 2, 'integrality')
                mod = 2**(last-p)
                codes[p,b,i] = C.numerator*pow(C.denominator, -1, mod) % mod
                S = i+1 if b else 1
                factor = 2**i-S
                for z in range(1, count):
                    total += rows
                    square = roots(C,z,last-p)
                    if square is None:
                        continue
                    soluble += rows
                    x, r, d = square
                    for m in range(last, first-1, -1):
                        n = m-p
                        ceiling = S*z*(1 << n)
                        if factor >= ceiling:
                            break
                        half = 1 << (n-d-1)
                        root = x % half
                        # All four solutions for the odd part modulo 2^(n-d).
                        for part in (root, half-root, half+root, 2*half-root):
                            u = part << r
                            while u*factor < ceiling:
                                check((C.numerator*u*u-C.denominator*z) % (1 << n) == 0, 'root')
                                sample = [p,b,i,z,m,str(u)]
                                small.append(sample)
                                if u*2**(m+i) % S == 0:
                                    readings.append(sample+[backwards(b,i,z,m,u)])
                                u += 2*half << r
        unclosed = sum(e[-1] is None for e in readings[tests:])
        panel.append([p,first,last,count,total,soluble,len(small)-start,len(readings)-tests,unclosed])
    # Compare only after completing the second search.
    old = json.loads(FIRST.read_bytes())
    stream = sha256()
    for (p,b,i),code in sorted(codes.items()):
        stream.update(f'{p} {b} {i} {code:x}\n'.encode())
    check(len(codes) == old['coefficients'] and stream.hexdigest() == old['digest'], 'coefficients')
    check(panel == old['table'], 'table')
    check(sorted(small) == sorted(old['offsets']), 'offsets')
    check(sorted(readings) == sorted(old['addresses']), 'moments')
    for p,b,i,m,u,h,n,_ in old['prior']:
        check(n == m-p and h == val((codes[p,b,i]*u*u-1) % 2**n + 2**n), 'prior')
    return dict(scope='Finite check using the same Lean implication. No forest enumeration.',
        coefficients=len(codes), digest=stream.hexdigest(), tuples=sum(row[4] for row in panel),
        soluble=sum(row[5] for row in panel), small=len(small), addresses=sorted(readings),
        unmetBits=[2*m-h if h is not None else None for _,_,_,_,m,_,h in sorted(readings)],
        oldCases=len(old['prior']), oldStillOpen=sum(h==n for *_,h,n,_ in old['prior']),
        sha256={str(f.relative_to(HERE.parents[1])):sha256(f.read_bytes()).hexdigest()
                for f in [Path(__file__),FIRST]})


if __name__ == '__main__':
    result = verify()
    if sys.argv[1:] == ['--record']:
        with OUT.open('x') as f:
            f.write(json.dumps(result, indent=2)+'\n')
    elif not sys.argv[1:]:
        check(result == json.loads(OUT.read_bytes()), 'changed')
    else:
        check(sys.argv[1:] == ['--probe'], 'usage')
    print({k:v for k,v in result.items() if k not in ('addresses','sha256')})
