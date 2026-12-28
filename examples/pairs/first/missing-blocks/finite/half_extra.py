"""Raise the original order requirement one bit at a time at each
whole address that passed the 2m test. The same address must pass all.
"""
import json,sys
from hashlib import sha256
from pathlib import Path

HERE = Path(__file__).resolve().parent
R = HERE.parents[1]/'receipt-archives/2026-12-22-room-a-stripes'
SOURCE = R/'half-search.json'
OUT = R/'half-extra.json'


def check(ok,msg):
    if not ok:
        raise ArithmeticError(msg)


def v(x):
    check(x, 'order of zero')
    return (x & -x).bit_length()-1


def extend(m,b,i,w,offset):
    u = int(offset)
    a,r = divmod(u*2**(m+i),1+b*i)
    a += i
    n = m-(i.bit_length()-1)
    k = b+2**m*(w*2**n+u)
    check(not r and 5*m<a<=k, 'address')
    depth = v(a-i)
    modulus = 1 << (3*m+depth)
    # The odd part of each binomial coefficient is updated modulo
    # the same precision. Removing twos before division is essential.
    odd,price,total = 1,0,0
    for j in range(5*m+1):
        if j:
            factor = k+1-j
            up,down = v(factor),v(j)
            price += up-down
            odd = odd*(factor >> up)*pow(j >> down,-1,modulus) % modulus
        discount = v(a-j)
        check(price>=0 and discount<=depth, 'precision')
        term = ((odd*pow((a-j) >> discount,-1,modulus)) << (price+j+depth-discount))
        total = (total-term if j%2 else total+term) % modulus
        if j>=4*m:
            e = j-4*m
            if total % (1 << (depth+2*m+e)):
                check(e>0, 'did not pass initial test')
                return e, v(total)-depth
    return None,None


def run():
    initial = json.loads(SOURCE.read_bytes())
    more = []
    for m,b,i,w,u,h in initial['addresses']:
        if h is None:
            e,price = extend(m,b,i,w,u)
            more.append([m,b,i,w,u,e,price])
    check(len(more)==sum(row[-1] for row in initial['table']),'cases')
    return dict(scope='Extra terms at the same addresses, through the first failing e or e=m.',
        columns=['m','b','i','w','u','firstFailureOrNull','orderAtFailureOrNull'], cases=more,
        sha256={str(f.relative_to(HERE.parents[1])):sha256(f.read_bytes()).hexdigest()
                for f in [Path(__file__),SOURCE]})


if __name__=='__main__':
    data=run()
    if sys.argv[1:]==['--record']:
        with OUT.open('x') as f:
            f.write(json.dumps(data,indent=1)+'\n')
    elif not sys.argv[1:]:
        check(json.loads(OUT.read_bytes())==data,'changed')
    else:
        check(sys.argv[1:]==['--probe'],'usage')
    print([(x[0],x[-2]) for x in data['cases']])
