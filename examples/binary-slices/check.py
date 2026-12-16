"""Finite controls for the universal slice theorems. Python standard library only."""
from itertools import combinations
from math import isqrt


def spectrum(weights):
    out = {0}
    for x in weights:
        new = {s+x for s in out}
        if out & new:
            return None
        out.update(new)
    return out


def candidates(n, total, start=1):
    if n == 1:
        if total >= start:
            yield (total,)
        return
    high = (total-n*(n-1)//2)//n
    for x in range(start, high+1):
        for tail in candidates(n-1, total-x, x+1):
            yield (x,)+tail


def prime(v):
    return v >= 2 and all(v % p for p in range(2, isqrt(v)+1))


def shapes(n):
    b = tuple(2**j for j in range(n))
    return ((2, 3, *b[2:]), (*b[:-2], b[-2]+1, b[-1]+1), (*b[:-1], b[-1]+2))


def check():
    for n in range(3,7):
        total = 2**n+1
        found = {w for w in candidates(n,total) if spectrum(w) is not None}
        assert found == set(shapes(n))
        print(n, "visits, complete integer list", sorted(found))
    for n in range(3,14):
        total = 2**n+1
        grid = set(range(total+1))
        m = 2**(n-2)
        records = [spectrum(w) for w in shapes(n)]
        for record, gap in zip(records, (1,m,2*m)):
            assert record is not None and grid-record == {gap,total-gap}
            kept = record-{2}
            assert kept | {total-x for x in kept} == record
        for left, right in combinations(records, 2):
            assert len(left-right) == len(right-left) == 2
        observed = [tuple(sorted(v for v in r if prime(v))) for r in records]
        largest = max(map(observed.count, observed))
        bits = (largest-1).bit_length()
        assert bits == (0 if n==3 else 1 if prime(2*m+1) or prime(3*m+1) else 2)
        if n%6 == 0:
            assert len(set(observed)) == 1
        print(n, "visits, extra bits", bits)
    assert spectrum((1,2,4))-{4} == spectrum((1,2,5))-{8}
    assert spectrum((1,2,3,6)) is None and spectrum((1,2,4,5)) is None
    sets = [{sum(p) for k in range(5) for p in combinations(w,k)}
            for w in [(1,2,3,6), (1,2,4,5)]]
    assert sets[0] == sets[1] == set(range(13))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    check()
