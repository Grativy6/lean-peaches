"""Independent exact-rational and integer controls for DYADIC.md.
The scan checks necessary conditions. It never constructs a root forest.
"""
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
from math import comb, lcm
import json, sys

HERE = Path(__file__).resolve().parent
OUT = HERE.parents[1]/'receipt-archives/2026-12-22-room-a-stripes/dyadic-check.json'


def require(ok, what):
    if not ok:
        raise ArithmeticError(what)


def order(v):
    require(v, 'zero')
    p, q = v.numerator, v.denominator
    return (p & -p).bit_length() - (q & -q).bit_length()


def residue(v, modulus):
    return (v.numerator * pow(v.denominator, -1, modulus)) % modulus


def long_coefficient(b, i, p):
    # Unreduced finite derivative. The diagonal j=i is omitted entirely.
    s = i.bit_length()-1
    def derivative(j):
        if j <= b:
            return -2
        return F(-(-1)**b * 2**j, j*comb(j-1, b))
    H = sum(F(1,j) for j in range(1,i-b))
    velocity = sum(F(derivative(j), i-j) for j in range(1,2**(p+3)-1) if j != i)
    pole = sum(F((-2)**j*comb(b,j), (i-j)**2) for j in range(b+1))
    factor = F((-1)**b*i*comb(i-1,b), 1+b*i)
    return 2**s*(H-b+factor*(velocity-2**i*pole/(1+b*i)))


def words(q, b):
    # A compact pattern observed on whole scales, separately from the
    # theorem for the first two terms of the correction.
    if b == 0:
        return [2,1,7]+[3]*(q-2)+[7]*q+[1]+[5]*(q-1)+[1]*(q-1)
    return [2,2,7,1]+[3]*(q-2)+[7]*q+[5,1]+[5]*(q-2)+[1]*(q-2)


def compare_prices():
    h, part, common = F(1), F(2), 1
    runs = []
    digest = sha256()
    count = direct = 0
    for s in range(1,11):
        c = 2**s
        observed = [[],[]]
        for i in range(c,2*c):
            common = lcm(common, i-1)
            if s >= 4:
                for b, R in enumerate((h-part, h-1-(part-1)/(i+1)+F(2**i,(i+1)**2))):
                    C = c*R
                    n = i-b-1
                    fee = int(i <= c+b)
                    require(order(C)==fee and -2**i <= R < 0, ('price',b,i))
                    require((common*(i+1)**2) % R.denominator == 0 and
                            common*(i+1)**2 <= 2**(3*i-5), ('size',b,i))
                    e = 2+fee
                    small = n//(2**(s-e))
                    hp = sum(F(2**e,j) for j in range(1,small+1))
                    corrections = sum(F(c*2**(j+b+1), (j+b+2)**b*(n-j)) for j in (0,1))
                    require(small <= 7 and residue(C-hp+corrections, 2**(e+1)) == 0, ('bits',b,i))
                    if fee:
                        require(residue(C,16)==2, ('leading',b,i))
                    if b==0 and i==16:
                        require(C==F(-32737017382,45045), 'first value')
                    if i>=64:
                        require(R < -2**20, ('far',b,i))
                    for p in range(s,8):
                        diff = long_coefficient(b,i,p) - C
                        require(not diff or order(diff)>=2**(p+1)-1, ('long',p,b,i))
                        direct += 1
                    observed[b].append(residue(C,8))
                    digest.update(f'{i} {b} {C} {fee} {residue(C,16)}\n'.encode())
                    count += 1
            h += F(1,i)
            part = 2*part+F(2,i)
        if s >= 4:
            for b in (0,1):
                require(observed[b]==words(c//4,b), ('pattern',s,b))
            runs.append(s)
    return dict(prices=count, longComparisons=direct, scales=runs, sha256=digest.hexdigest())


def mirrors():
    # Lift with the integer numerator after dividing by two. Start at
    # 1 mod 4. At each precision change only the necessary lower bit.
    A, D, u = 16368508691, 45045, 1
    digest = sha256()
    examples = []
    windows = selected = cleared = 0
    nearest = None
    first_skipped = None
    for m in range(9,4097):
        d = m-5
        if (A*u*u+D) % (1<<d):
            u += 1<<(d-2)
        if m<28:
            continue
        B, p = 1<<(m-6), m.bit_length()-1
        L = 1<<(m-p)
        require(0<u<B and u%4==1 and (A*u*u+D) % (1<<d)==0, ('lift',m))
        if m==28:
            require(u==2905037 and 56*abs(59*(8*B+u)-8*2**m)<2**m,'example28')
        pair = [B+u, 2*B-u]
        require(sum(pair)==3*B and pair[0]!=pair[1], ('reflection',m))
        flags = []
        for j,y in enumerate(pair):
            t = 8*B+y
            require(B<=y<2*B and t<=2**(m-1) and y%2 and t>>(m-4)==2, ('location',m))
            require((A*y*y+D) % (1<<d)==0 and 2**16*y>=t, ('separate',m))
            upper = p<6 or 2*(t%L)>=L
            flags.append(upper)
            selected += int(upper)
            if not upper and first_skipped is None:
                first_skipped = [m,j]
            # Directly reject the size requirement for every scale.
            for s in range(4,p+1):
                offset = t % (1<<(m-s))
                exponent = m+s-(1<<s)
                require(offset>=1<<exponent, ('small offset',m,j,s))
                step = [offset.bit_length()-1-exponent, m, j, s]
                if nearest is None or step < nearest:
                    nearest = step
                windows += 1
            cleared += 1
            digest.update(f'{m} {j} {y} {int(upper)}\n'.encode())
        if p>=6:
            require(sum(flags)==1 and sum(y%L for y in pair)==L,('opposite',m))
        else:
            require(all(flags),('early',m))
        if m in (28,64,128,371,512,1045):
            examples.append(dict(m=m, base=str(u), offsets=list(map(str,pair)), direct=flags))
    return dict(widths=4096-28+1, mirrorOffsets=cleared, direct=selected,
                allScaleTests=windows, leastSpareBits_m_index_s=nearest,
                firstOther=first_skipped, examples=examples, sha256=digest.hexdigest())


def run():
    return dict(scope='Price and finite size tests only. No root enumeration.',
                prices=compare_prices(), pairs=mirrors(),
                sha256={str(Path(__file__).relative_to(HERE.parents[1])):sha256(Path(__file__).read_bytes()).hexdigest()})


if __name__=='__main__':
    result = run()
    if sys.argv[1:]==['--record']:
        with OUT.open('x') as f:
            f.write(json.dumps(result,indent=2)+'\n')
    elif not sys.argv[1:]:
        require(json.loads(OUT.read_bytes())==result,'changed')
    else:
        require(sys.argv[1:]==['--probe'],'usage')
    print(result['prices'])
    print({k:v for k,v in result['pairs'].items() if k!='examples'})
