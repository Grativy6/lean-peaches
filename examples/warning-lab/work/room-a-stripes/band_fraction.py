"""Check the written finite simplification in SQUARE-LAW.md.
Compute one rational number per start and sample, reused at every p.
The two main searches use the original coefficients and need no simplification.
"""
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
import json
import sys

HERE = Path(__file__).resolve().parent
R = HERE.parents[1] / 'receipt-archives/2026-12-22-room-a-stripes'
SOURCE = R / 'band-check.json'
OUT = R / 'band-fraction.json'


def check(ok, reason):
    if not ok:
        raise ArithmeticError(reason)


def order(n):
    check(n, 'zero order')
    return (n & -n).bit_length()-1


def reduced():
    # A_i/2^i = sum_{j=1}^{i-1} 1/(j*2^j)
    h = a = F(0)
    terms = {}
    for i in range(1, 512):
        A = a*2**i
        if i >= 16:
            terms[0,i] = h-A
            terms[1,i] = h-1-(A-1)/(i+1)+F(2**i, (i+1)**2)
        a += F(1,i*2**i)
        h += F(1,i)
    return terms


def audit():
    terms = reduced()
    fraction = 16*terms[1,19]
    check(fraction == F(-206538059723,765765), 'sample 19')
    period = next(j for j in range(1, 121) if 2**j % fraction.denominator == 1)
    transcript = sha256()
    count, sample = 0, []
    for p in range(4, 9):
        modulus = 2**(2**(p+1)-1-p)
        for b in (0, 1):
            for i in range(16, 2**(p+1)):
                value = terms[b,i]*2**p
                check(value.denominator % 2, 'unit')
                code = value.numerator*pow(value.denominator, -1, modulus) % modulus
                transcript.update(f'{p} {b} {i} {code:x}\n'.encode())
                if b == 1 and i == 19 and p in (4,8):
                    sample.append(str(code))
                count += 1
    main = json.loads(SOURCE.read_bytes())
    check(count == main['coefficients'] and transcript.hexdigest() == main['digest'], 'agreement')
    orders, tails = [], []
    for p,b,i,z,m,u in main['offsets']:
        check((p,b,i,z) == (8,1,19,16), 'sample')
        v = order(fraction.numerator*int(u)**2-fraction.denominator)
        check(v >= m-12, 'required bits')
        orders.append(v)
        tails.append(int(u) % 4096)
    old = order(fraction.numerator*1975**2-fraction.denominator)
    check(old == 13 and set(tails) == {1975, 4096-1975}, 'low bits')
    return dict(scope='Finite agreement of the short rational expression and full coefficients.',
        distinctInputs=len(terms), residues=count, digest=transcript.hexdigest(),
        normalized=str(fraction), period=period, sample19=sample, orders=orders,
        lastTwelve=tails, priorOrder=old,
        sha256={str(f.relative_to(HERE.parents[1])):sha256(f.read_bytes()).hexdigest()
                for f in [Path(__file__),SOURCE]})


if __name__ == '__main__':
    data = audit()
    if sys.argv[1:] == ['--record']:
        with OUT.open('x') as f:
            f.write(json.dumps(data, indent=2)+'\n')
    elif not sys.argv[1:]:
        check(data == json.loads(OUT.read_bytes()), 'changed')
    else:
        check(sys.argv[1:] == ['--probe'], 'usage')
    print(data['residues'],data['normalized'],data['period'],data['orders'])
