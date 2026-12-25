"""Independent finite checks for Under the Cloth. Python 3.11+, no packages."""
from functools import lru_cache
from itertools import combinations

if not __debug__:
    raise SystemExit("Keep assertions enabled.")


def assignments(n, ring):
    """Build actual sales first, keeping the words with one false sign."""
    m = n if ring else n - 1
    answer = [{}, {}]
    for x in range(1 << n):
        right = x >> 1 | ((x & 1) << (n - 1))
        mistakes = ~(right ^ x) & ((1 << m) - 1)
        if mistakes.bit_count() != 1:
            continue
        k = mistakes.bit_length() - 1
        page = answer[int(bool(x & mistakes))]
        assert k not in page
        page[k] = x
    assert all(set(page) == set(range(m)) for page in answer)
    assert all(answer[0][j] ^ answer[1][j] == (1 << n)-1 for j in range(m))
    return answer


def optimum(m, valid):
    """Try each private class containing the first unassigned sign."""
    @lru_cache(None)
    def split(left):
        if not left:
            return 0
        low = left & -left
        subset = left
        best = m+1
        while subset:
            if subset & low and subset in valid:
                best = min(best, max(subset.bit_count(), split(left ^ subset)))
            subset = (subset-1) & left
        return best
    return split((1 << m)-1)


def visit(n, ring):
    m = n if ring else n-1
    pages = assignments(n, ring)
    triples = [sum(1 << j for j in seq)
               for seq in combinations(range(m), 3)
               if (seq[1]-seq[0]) % 2 and (seq[2]-seq[1]) % 2]
    allowed = set()
    # A subset of fault locations is the observer's actual candidate set.
    for mask in range(1, 1 << m):
        positions = [i for i in range(m) if mask >> i & 1]
        predicted = any(mask & t == t for t in triples)
        for page in pages:
            lo, hi = (1 << n)-1, 0
            for j in positions:
                lo &= page[j]
                hi |= page[j]
            assert predicted == (lo == 0 and hi == (1 << n)-1), (n, ring, mask)
        if predicted:
            allowed.add(mask)
    if m >= 3:
        assert min(x.bit_count() for x in allowed) == 3
        assert all(7 << a in allowed for a in range(m-2))
        groups = m // 3
        cap = (m+groups-1)//groups
        pos = 0
        for i in range(groups):
            width = m//groups + int(i >= groups-m%groups)
            assert width <= cap and ((1 << width)-1) << pos in allowed
            pos += width
        assert pos == m
    else:
        assert not allowed
        cap = m+1
    if m <= 12:
        assert optimum(m, allowed) == cap
    print(f"{'Ring' if ring else 'Line':4} {n:2} {m:2} {len(allowed):7} {len(triples):4}",
          cap if cap<=m else '-')
    return 2*((1 << m)-1)


print('Kind  n  m private  3s plan')
cases = 0
for stalls in range(2,18):
    cases += visit(stalls,False)
    if stalls%2:
        cases += visit(stalls,True)
print('PASS',cases,'nonempty candidate sets with the announced amount fixed.')
print('All binary words through 17 stalls, both amounts, odd rings and all lines.')
print('Exact partition search through 12 signs. Larger plans checked by construction.')
