"""Independent arithmetic for PEAR 117. All integers, no table imports."""
from math import comb

B = 26_496_745_749_838
S = 1 << 46
A = 2*B+1
R = A+2*S


def order(x):
    return (x & -x).bit_length()-1 if x else 10**9


def prefix(k, a, d, c):
    # Form the product at a first. Divide it by each linear term separately.
    # Accumulate the signed Lagrange contributions. Use all retained coefficients.
    p = [1,0,0,0]
    for j in range(c+1):
        p = [(a-j)*u+v for u,v in zip(p,[0]+p)]
    out = [0]*4
    for i in range(c+1):
        w = (-2)**i * comb(k,i)
        last = 0
        for r,z in enumerate(p):
            last, rem = divmod(z-last,a-i)
            assert not rem
            out[r] += w*last
    orders = [order(x)+d*j for j,x in enumerate(out)]
    v = min(orders)
    assert v < 4*d
    return v, max(i for i,m in enumerate(orders) if m == v)


def samples(k, a, d):
    return (k+2**d-a)//2**d


def measure(t):
    return (t+1)//2+1, (t+3)//4+1-t%2, (t+1)//4+t%2


def fork():
    for t in [*range(8),15,47,256,2**90+2]:
        k=B+t*S
        degrees = []
        for a,d in [(A,47),(A,48),(R,48)]:
            v,m = prefix(k,a,d,94)
            p = sum(order(a-i) for i in range(95))
            assert p == 95 and v+d <= p+94
            assert v+1 <= p+47
            assert min(48+i-(i.bit_length()-1)-order(a-i) for i in range(1,95)) >= 47
            degrees.append(m+samples(k,a,d))
        assert tuple(degrees) == measure(t)
    print('three coefficient tests on 12 inputs including t=2^90+2')
    print('t   k                  degree     slots at depth 50    further bits')
    for t in range(8):
        k = B+t*S
        assert prefix(k,A,47,98) == (143,1)
        positions=[]
        for j in range(8):
            y=A+2*S*j
            v,m=prefix(k,y,50,98)
            assert 98+98 >= 50+v
            assert v == 143+min(3,order(j-t))
            assert m == (j==t)
            assert m+int(y<=k) in [0,1]
            if m or y<=k:
                positions.append(j)
        assert positions == [*range((t+1)//2),t]
        p,l,r = measure(t)
        assert p == len(positions)
        assert l == sum(j%2==0 for j in positions)
        assert r == sum(j%2 for j in positions)
        first = next(m for m in range(4) if len({j%2**m for j in positions})==p)
        assert first==t.bit_length()
        print(f'{t}   {k:16}  {(p,l,r)!s:11}{positions!s:21}{first}')


def counts():
    bins,by_total={},{}
    for t in range(1<<16):
        p,l,r = measure(t)
        assert p == l+r and (l>r)==(t%2==0)
        assert 2*p-(2 if l>r else 3) == t
        bins.setdefault(tuple(sorted((l,r))),[]).append(t)
        by_total.setdefault(p,[]).append(t)
    assert [v for v in bins.values() if len(v)>1] == [[t,t+1] for t in range(3,65535,4)]
    assert [v for v in by_total.values() if len(v)>1] == [[t,t+1] for t in range(1,65535,2)]
    print('65536 inputs, 16383 sorted ties, 32767 parent ties, zero ordered ties')
    for t in range(160):
        q = [*range((t+1)//2),t]
        for m in range(1,161):
            assert (len(set(x%m for x in q))==len(q))==(m>t)
    print('25600 arithmetic template trials, including nonbinary moduli')


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    fork()
    counts()
    print('PASS polynomial and decoder controls')
