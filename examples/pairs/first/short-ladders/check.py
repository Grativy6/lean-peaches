"""Recompute the small screens and lift the surviving coordinates with Python integers."""
from math import comb, factorial
from pathlib import Path
import re


def count(n, k=18):
    return sum(comb(n, j) for j in range(k + 1))


def v(x):
    assert x > 0
    return (x & -x).bit_length()-1


def cap(k, w):
    return (k-1)*w + (k//2 if k % 2 else 0)


def start(k):
    return k*(k-1).bit_length() + cap(k, 0)


def screens():
    # One complete period modulo 256. Derive the period by checking every
    # initial column. Pascal addition preserves equality with the row 4096 later.
    assert all(count(4096, k) % 256 == 1 for k in range(19))
    rows = [count(n) for n in range(4096)]
    assert all((rows[a+512]+rows[a]-2*rows[a+256]) % 256 == 0 for a in range(3584))
    print('depth / distinct endings of 6, 7 and 8 bits')
    profile = []
    for d in range(9):
        live = [n for n, z in enumerate(rows) if not z % (1 << d)]
        menus = [sorted({n % m for n in live}) for m in (64,128,256)]
        profile.append([len(a) for a in menus])
        print(d, *profile[-1])
        if d == 5:
            assert menus[0] == [*range(3,19),26,37]
        if d == 7:
            next_drop = set(menus[2])
    assert profile == [[64,128,256],[48,96,192],[32,64,128],[24,40,80],
                       [20,28,48],[18,22,32],[17,18,22],[17,18,20],[17,17,18]]
    assert next_drop-set(menus[2]) == {101,229}
    pairs = [(a,b) for a in menus[2] for b in menus[2] if a < b and a%64 == b%64]
    assert pairs == [(37,165)]
    assert v(rows[37]) == 36 and rows[37] == 2**36
    assert v(rows[165]) == 10 and rows[165] != 2**10
    assert rows[101]%256 == 128 and rows[229]%256 == 128
    print('byte list', *menus[2])
    print('shared low six bits', pairs, '37 is a hit, 165 is not')
    return menus[2]


def lift(addresses):
    # Recover the seeds from scratch by refining residues of n, using
    # ord_2(18!) = 16. Each new input bit raises precision by at least one
    # since the binomial partial sum has period 2^(d+4) modulo 2^d here.
    # Check that premise for each d directly by the same Pascal argument.
    rows = list(range(16))
    for d in range(1,23):
        mod = 1 << d
        assert all(count(16*mod,k) % mod == 1 for k in range(19))
        rows = [n+t*8*mod for n in rows for t in [0,1] if count(n+t*8*mod)%mod==0]
    starts = sorted({n % 2**20 for n in rows})
    assert len(starts)==18 and sorted(n%256 for n in starts)==addresses
    seeds = []
    for n in starts:
        r = 20
        q = v(count(n+2**r)-count(n)) + v(factorial(18))
        assert 32 <= q <= 38 and q-16 <= v(count(n))
        seeds.append((n,q))
        x = n
        for i in range(112):
            a, b = count(x), count(x+2**r)
            assert v(b-a)==q-16 and v(a)>=q-16
            x += (1 if v(a)==q-16 else 2) * 2**r
            q += 1
            r += 1
        assert x%2**20==n and count(x)%2**128==0 and x > 10**36
    here = Path(__file__).resolve().parent
    lean = (here/'lean/pinned/Forever.lean').read_text(encoding='utf8')
    rocq = (here/'rocq/pinned/Forever.v').read_text(encoding='utf8')
    for x,q in seeds:
        assert f'({x},{q})' in lean and f'({x},{q}%nat)' in rocq
    print('independent reconstruction of',len(seeds),'seeds and 112 moves each to 128 or more zeros')


def sparse():
    cases = 0
    for k in range(2,31):
        fee = k//2 if k%2 else 0
        old = k*(k.bit_length()+1) + ((k.bit_length()-1)+(k-3)//2 if k%2 else 0) + k-1
        assert start(k)<old
        for h in range(8):
            t = start(k)+(k-1)*h
            assert k*(t-(k-1).bit_length()) == cap(k,t+h)
            assert cap(k,t+h) == (k-1)*(t+h)+fee
            cases += 1
        rows = [count(n,k) for n in range(4096)]
        for w in range(11):
            mask = (1 << (w+1))-1
            words = {n & mask for n,s in enumerate(rows) if v(s)>=cap(k,w)}
            assert len(words)<=k
        assert all((n//k)**k <= comb(n,k) for n in range(1,513))
    assert start(18) == 90 and cap(18,5) == 85
    assert [n for n in range(8) if count(n,2)%4==0] == [2,5]
    assert [n for n in range(8) if count(n,2)%2==0] == [1,2,5,6]
    assert all(count(n,2)%4==0 for n in [2,10,18])
    print('k=2..30, rows 0..4095, endings 1..11 bits,',cases,'band boundaries')
    print('control k=2, three-bit words, two zeros give 2 and 5, one zero gives 1,2,5,6')
    print('control rows 2,10,18 have one ending and all pass two zeros')
    print('k=18 entry exponent 90 instead of 125, initial ceiling lower by 630')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    lift(screens())
    sparse()
    print('PASS exact finite arithmetic')
