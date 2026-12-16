"""Independent finite control. Start from weights and enumerate actual subsets."""
from collections import Counter
from itertools import combinations, product
from math import isqrt


def make(n):
    binary = [1 << i for i in range(n)]
    a, b, c = (binary[:] for _ in range(3))
    a[:2] = [2, 3]
    b[-1] += 1
    b[-2] += 1
    c[-1] += 2
    for weights in (a, b, c):
        sums = [0]
        for x in weights:
            sums += [x + y for y in sums]
        assert len(set(sums)) == 2**n and sum(weights) == 2**n + 1
        yield sorted(sums)


def is_prime(x):
    return x >= 2 and all(x % d for d in range(2, isqrt(x) + 1))


def profile(row, q):
    return tuple(sorted(Counter(x % q for x in row).items()))


def code(row):
    return sum((x % 10 == 1) - (x % 10 in (3, 5)) for x in row) % 3


def stretches(row):
    bits = sum(1 << x for x in row)
    yield bits, 0
    for start in range(len(row)):
        left = bits
        for last in range(start, len(row)):
            left ^= 1 << row[last]
            yield left, last - start + 1


def separated_losses(row):
    bits = sum(1 << x for x in row)
    for n in range(3):
        for lost in combinations(row, n):
            yield bits ^ sum(1 << x for x in lost), n


def minimum(a, b):
    return min(max(a[x], b[x]) for x in a.keys() & b.keys())


def probe(bits, m):
    def yes(x):
        return bool(bits & (1 << x))
    if yes(1):
        return 2 if yes(m) or yes(3*m+1) else 1
    if not yes(4*m):
        return 0
    return 2 if yes(3*m+1) else 1


def damage(n, rows, primes):
    m = 2**(n-2)
    runs = [dict(stretches(r)) for r in rows]
    arbitrary = [dict(separated_losses(r)) for r in rows]
    price = []
    for i, j in combinations(range(3), 2):
        observed = minimum(runs[i], runs[j])
        assert observed == (2*m if i == 1 else 4*m-2)
        assert minimum(arbitrary[i], arbitrary[j]) == 2
        if primes[i] == primes[j]:
            price.append(observed)
    assert min(price, default=None) == (None if n == 3 else 2*m if len(set(primes)) == 1 else 4*m-2)
    assert all(probe(bits, m) == i for i, results in enumerate(runs)
               for bits, size in results.items() if size < 2*m)
    return sum(map(len, runs)), sum(map(len, arbitrary))


def weight_search():
    # Only the four lengths below are needed for a negative control.
    counts = [[Counter(x % 10 for x in row) for row in make(n)] for n in range(3, 7)]
    def separates(w, modulus=None):
        for three in counts:
            results = [sum(c[x]*weight for x, weight in enumerate(w)) for c in three]
            if len({y % modulus if modulus else y for y in results}) != 3:
                return False
        return True
    assert not any(separates(w) for w in product(range(2), repeat=10))
    by_size = Counter(sum(x != 0 for x in w) for w in product(range(3), repeat=10)
                      if separates(w, 3))
    assert min(by_size) == 3
    print("One subset count fails for all 1,024 masks. Modulo 3 tables by support", sorted(by_size.items()))


def main():
    if not __debug__:
        raise RuntimeError("Run without optimization to keep the assertions active")
    runs = arbitrary = 0
    for n in range(3, 15):
        rows = list(make(n))
        primes = [tuple(filter(is_prime, r)) for r in rows]
        assert len({sum(r) for r in rows}) == 1
        assert len({code(r) for r in rows}) == 3
        if n <= 7:
            r, a = damage(n, rows, primes)
            runs += r
            arbitrary += a
        for q in range(1, 41):
            profiles = [profile(r, q) for r in rows]
            squares = [sum(x*x for x in r) % q for r in rows]
            odd = q
            while odd % 2 == 0:
                odd //= 2
            if q % 2 == 0 and odd >= 5:
                assert len(set(profiles)) == 3
            if is_prime(q) and q > 2:
                for i, j in combinations(range(3), 2):
                    assert (profiles[i] == profiles[j]) == (squares[i] == squares[j])
            if q == 17:
                assert (len(set(profiles)) == 3) == (n % 8 not in (1, 2, 6))
            if q == 7:
                assert (len(set(profiles)) == 3) == (n % 3 == 0)
            if n % 6 == 0:
                assert len(set(primes)) == 1
                if q < 7:
                    assert len(set(profiles)) < 3
                if q == 7:
                    assert squares == [3, 1, 6]
            if n == 4 and q == 9:
                assert squares[0] == squares[1] and profiles[0] != profiles[1]
        if n == 6:
            a, b, _ = rows
            assert all(profile(a, q) == profile(b, q) for q in (2, 5))
            assert all(sum(pow(x, s, 10) for x in a) % 10 ==
                       sum(pow(x, s, 10) for x in b) % 10 for s in range(101))
            assert list(map(code, rows)) == [1, 2, 0]
    print("Actual subset sums, 3..14 visits, moduli 1..40. All controls passed.")
    print("3..7 visits. One interval including empty", runs, "and up to two arbitrary losses", arbitrary)
    weight_search()


if __name__ == "__main__":
    main()
