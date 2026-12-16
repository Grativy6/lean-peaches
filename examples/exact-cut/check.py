"""Independent finite controls, starting with subsets of actual weights."""
from itertools import combinations, product
from math import comb


def rows(n):
    b = [2**j for j in range(n)]
    designs = ([2, 3, *b[2:]], [*b[:-2], b[-2]+1, b[-1]+1], [*b[:-1], b[-1]+2])
    result = []
    for w in designs:
        raw = sorted(sum(x for x, chosen in zip(w, mask) if chosen)
                     for mask in product((0, 1), repeat=n))
        assert len(set(raw)) == len(raw) == 2**n and raw[-1] == 2**n+1
        result.append(raw)
    return result


def cuts(row, d):
    for i in range(len(row)-d+1):
        yield frozenset(row[:i]+row[i+d:])


def outcomes(sources, query):
    return [{tuple(int(x in remnant) for x in query) for remnant in group}
            for group in sources]


def separates(sources, query):
    words = outcomes(sources, query)
    return all(left.isdisjoint(right) for left, right in combinations(words, 2))


def candidates(m):
    return {(1, m, 3*m+1, 4*m), (1, m, 2*m+1, 3*m+1), (m, 2*m, 3*m+1, 4*m)}


def exhaustive(original, d):
    """Each bit is one pair of different labels with specified cut locations."""
    groups = [list(cuts(s, d)) for s in original]
    L = len(original[0])
    differences = [0]*(L+2)
    pairs = 0
    for U, V in combinations(groups, 2):
        for left, right in product(U, V):
            for x in left ^ right:
                differences[x] |= 1 << pairs
            pairs += 1
    assert pairs == 3*(L+1-d)**2
    all_pairs = (1 << pairs)-1
    valid = set()
    scanned = 0
    for width in range(5):
        subtotal = 0
        for q in combinations(range(L+2), width):
            subtotal += 1
            mask = 0
            for x in q:
                mask |= differences[x]
            if mask == all_pairs:
                valid.add(q)
        assert subtotal == comb(L+2, width)
        scanned += subtotal
    assert all(separates(groups, q) for q in valid)
    print("lost", d, "pairs", pairs, "menus", scanned, "winners", sorted(valid))
    return valid


def main():
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    for n in range(3, 8):
        data = rows(n)
        L, m = 2**n, 2**(n-2)
        checked = worlds = 0
        for d in range(1, L+1):
            groups = [list(cuts(s, d)) for s in data]
            assert all(len(set(u)) == L-d+1 for u in groups)
            worlds += sum(map(len, groups))
            if d >= 2*m:
                assert not set(groups[1]).isdisjoint(groups[2])
            else:
                assert all(set(a).isdisjoint(b) for a, b in combinations(groups, 2))
            # L+2 is a representative of every address beyond the grid.
            for x in range(L+3):
                result = separates(groups, (1, m, 3*m+1, x))
                expected = d < 2*m and (x == 4*m or (d == m+1 and x == 2*m+1))
                assert result == expected, (n, d, x)
                checked += 1
        assert worlds == 3*L*(L+1)//2 and checked == L*(L+3)
        print(n, "visits", worlds, "cut cases", checked, "fourth-address tests")
        if n <= 6:
            expected = candidates(m)
            if m == 2:
                expected.add((2, 4, 5, 7))
            assert exhaustive(data, m+1) == expected
        if n == 6:
            for d in (16, 18):
                assert exhaustive(data, d) == {(1, 16, 49, 64)}
            # Each letter is repeated as part of three whole passes.
            groups = [list(cuts(s, 17)) for s in data]
            for menu in candidates(m):
                variants = []
                for words in outcomes(groups, menu):
                    damaged = set()
                    for word in words:
                        v = word*3
                        damaged.add(v)
                        for k in range(len(v)):
                            damaged.add(v[:k]+(1-v[k],)+v[k+1:])
                    variants.append(damaged)
                assert all(a.isdisjoint(b) for a, b in combinations(variants, 2))
            print("Three schedules tested against one wrong reply at any position.")


if __name__ == "__main__":
    main()
