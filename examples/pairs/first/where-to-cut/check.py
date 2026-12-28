"""Independent finite controls for the fourteen-swap reader. Python 3.11+."""
from functools import cache
from itertools import combinations
from math import comb


def count(n):
    return sum(comb(n, j) for j in range(15))


def bit(i, t):
    return count(15 + i + t) % 2


def note(r, i):
    return int((i % 16 >= r) != (i >= 15))


def sweep(c, d):
    first = range(0, -2*(d-1), -2) if c == 0 else range(3, 3+2*(d-1), 2)
    return [t % 16 for t in first] + [(first[-1] + (-1 if c == 0 else 1)) % 16]


def walk(i, c, d):
    offsets = sweep(c, d)
    record = []
    for t in offsets[:-1]:
        a = bit(i, t)
        record.append(a)
        if a:
            return tuple(record + [bit(i, t + 1)] * (d - len(record)))
    return tuple(record + [bit(i, offsets[-1])])


def lower_cost(domain, active, cols):
    # Find the optimum from scratch. A leaf means one live start or all silent.
    @cache
    def price(xs):
        if not xs & active or xs.bit_count() <= 1:
            return 0
        return 1 + min(max(price(y), price(xs ^ y)) for col in cols
                       if (y := col & xs) and y != xs)
    return price(domain)


def check():
    for n in range(15, 160):
        s = count(n)
        assert (s & (s-1) == 0) == (n == 29)
        assert s % 2 == ((n-15) % 16 < 2)
    print('Finite count control from row 15 through 159. Only 29 rings.')
    masks = [sum(bit(i, t) << t for t in range(16)) for i in range(16)]
    assert all(bit(i, t) == ((i+t) % 16 < 2) for i in range(48) for t in range(48))
    cols = [sum(bit(i, t) << i for i in range(16)) for t in range(16)]
    live = (1 << 15)-1

    def works(panel):
        return len({m & panel for m in masks[:15]}) == 15

    prefix = next(j for j in range(17) if works((1 << j)-1))
    assert prefix == 14 and masks[2] % 8192 == masks[3] % 8192
    fixed = [0] * 17
    for panel in range(65536):
        if works(panel):
            fixed[panel.bit_count()] += 1
    assert not sum(fixed[:10]) and fixed[10] > 0
    assert works(sum(1 << (i+i//2) for i in range(10)))
    assert lower_cost(live, live, cols) == 8
    print('All 65,536 panels. Working totals by sizes 10 to 16', fixed[10:])
    print('Direct prices for prefix, fixed panel and adaptive tree', prefix, 10, 8)

    prices = []
    for r in range(16):
        left = (1 << r)-1
        # Phase 15 has no live copy. Its note goes to tree zero.
        costs = [lower_cost(65535, left, cols), lower_cost(live, live ^ left, cols)]
        d = max(costs)
        assert d == max(r, 15-r)//2 + 1
        prices.append(d)
    print('Minimax over all next probes for cuts 0 to 15', prices)

    leads = 0
    for u in range(16):
        for l in range(u+1):
            d = max(prices[l:u+1])
            assert d == 1 + max(u, 15-l)//2
            table = {}
            for r in range(l, u+1):
                for i in range(48):
                    c = note(r, i)
                    k = (r-l, c, walk(i, c, d))
                    target = 14-i if i < 15 else None
                    assert table.setdefault(k, target) == target
                    leads += 1
    print('One tree pair per price serves all 136 intervals.', leads, 'schedule comparisons.')

    for r, s in combinations(range(16), 2):
        i, j = r, r+16
        assert note(r, i) == note(s, j) and masks[i] == masks[j % 16]
        t = 14-i
        assert 15+i+t == 29 and 15+j+t == 45
        assert count(29) == 2**28 and count(45).bit_count() > 1
    print('All 120 pairs of different cuts require different public names.')
    print('Example for cuts 6 and 9. Starts 21 and 37, note', note(6, 6),
          'and same parity stream. At +8, counts', count(29), 'and', count(45))


if __name__ == '__main__':
    check()
