"""Exact finite sample-seven test. See SEVEN.md.
One lifted square root and bit masks over every tested width.
Only --record writes to the archive.
"""
from pathlib import Path
from hashlib import sha256
import json,sys

HERE = Path(__file__).resolve().parent
R = HERE.parents[1]/'receipt-archives/2026-12-22-room-a-stripes'
OUT = R/'seven-bits.json'
END = 2**22
EXTRA = 24


def require(ok,message):
    if not ok:
        raise ArithmeticError(message)


def order(n):
    require(n,'zero')
    return (n & -n).bit_length()-1


def lift(bits):
    # r is the inverse square root of -6735, starting from 1 mod 4.
    # Then a = -15 r solves 449 a^2 + 15 = 0.
    r,n = 1,3
    while n<bits:
        n = min(2*n-2,bits)
        r = (r*(3+6735*r*r) >> 1) & ((1 << n)-1)
    a = (-15*r) & ((1 << bits)-1)
    require(a%4==1 and (449*a*a+15)%(1 << bits)==0,'lift')
    return a


def digest(x,n):
    return sha256(x.to_bytes((n+7)//8,'little')).hexdigest()


def sample(y,m,sign,theta):
    n = m-2
    B = 1 << n
    u = y & (B-1)
    e = order(((y >> n)^theta)&((1 << (EXTRA+1))-1))
    require(15*u<B and u%2 and 0<e<=EXTRA,'example')
    shifted = 201601*u+339113*B
    v = order(449*shifted*shifted+15*201601**2)
    require(v==m+e-1,'translated square')
    # No digit expansion of a million-place offset is needed in the record.
    return dict(m=m,sign=sign,firstFailure=e,offsetBits=u.bit_length(),offsetDigest=digest(u,n),
                lower16=f'{u%65536:016b}',nextBits=''.join(str((y >> (n+j))&1) for j in range(EXTRA+1)),
                translatedOrder=v)


def run():
    N = END+EXTRA
    a = lift(N)
    theta = 339113*pow(201601,-1,2**(EXTRA+1)) % 2**(EXTRA+1)
    columns,examples = [],[]
    for sign in (1,-1):
        y = sign*a % (1 << N)
        different = y ^ (15*y)
        # Bit n stands for m=n+2. At a position where bit n is 1
        # the first four bits of -floor(y/2^n) differ from the four
        # bits of floor(y/2^n) by XOR 1110. Detect zero carry.
        hits = y & ~different & (different>>1) & (different>>2) & (different>>3)
        hits &= (1 << (END-1))-(1 << 26)
        rows = []
        for e in range(EXTRA+1):
            raw = y >> e
            hits &= raw if theta & (1 << e) else ~raw
            first = (hits & -hits).bit_length()+1 if hits else None
            rows.append([e,hits.bit_count(),first,digest(hits,END)])
            if e==16:
                pos = hits
                while pos:
                    bit = pos & -pos
                    examples.append(sample(y,bit.bit_length()+1,sign,theta))
                    pos -= bit
        require(hits==0,'budget exhausted')
        columns.append(rows)
    totals = [l[1]+r[1] for l,r in zip(*columns)]
    return dict(scope='Second allowance, i=7, w=1, odd offset, 15u<2^(m-2). Each count is a necessary test.',
        start=28,end=END,extra=EXTRA,template=''.join(str(theta>>j&1) for j in range(EXTRA+1)),
        rootBits=N,rootDigest=digest(a,N),columns=['extra','count','firstWidthOrNull','maskDigest'],
        positive=columns[0],negative=columns[1],totals=totals,through16=sorted(examples,key=lambda x:x['m']),
        sha256={str(Path(__file__).relative_to(HERE.parents[1])):sha256(Path(__file__).read_bytes()).hexdigest()})


if __name__=='__main__':
    data=run()
    if sys.argv[1:]==['--record']:
        with OUT.open('x') as f:
            f.write(json.dumps(data,indent=2)+'\n')
    elif not sys.argv[1:]:
        require(json.loads(OUT.read_bytes())==data,'changed')
    else:
        require(sys.argv[1:]==['--probe'],'usage')
    print(data['totals'])
    print([(e['m'],e['sign'],e['firstFailure']) for e in data['through16']])
