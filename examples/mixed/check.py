"""Independent exact checks for shortest fixed lists. Standard Python, no Lean imports."""
from itertools import combinations, combinations_with_replacement, product
from math import comb


def rows(n):
    weights = [1 << i for i in range(n)]
    a, b, c = (weights.copy() for _ in range(3))
    a[:2] = [2, 3]
    b[-2] += 1
    b[-1] += 1
    c[-1] += 2
    for w in (a, b, c):
        all_sums = sorted(sum(s) for size in range(n+1) for s in combinations(w, size))
        assert len(set(all_sums)) == 2**n and all_sums[-1] == 2**n+1
        lost = 2**(n-2)+1
        yield [frozenset(all_sums[:start]+all_sums[start+lost:])
               for start in range(2**n+1-lost)]


def requirements(groups):
    """Drop supersets only. Meeting a smaller support meets every larger one."""
    differences = set()
    total = 0
    for left, right in combinations(groups, 2):
        for r, t in product(left, right):
            differences.add(tuple(sorted(r ^ t)))
            total += 1
    assert total == 3*len(groups[0])**2
    minimal = []
    for choice in sorted(differences, key=lambda xs: (len(xs), xs)):
        if not any(c.issubset(choice) for c in minimal):
            minimal.append(frozenset(choice))
    assert all(any(c.issubset(d) for c in minimal) for d in differences)
    assert all(tuple(sorted(c)) in differences for c in minimal)
    return minimal


def search(constraints, g):
    """Branch on a still-unmet difference. No assumed four-block decomposition."""
    shortest = 4*g
    seen = set()
    wins = set()

    def visit(prefix, needs):
        if prefix in seen:
            return
        seen.add(prefix)
        forced = set()
        lower = 0
        branch = None
        for diff, need in zip(constraints, needs, strict=True):
            if need > 0:
                if branch is None:
                    branch = diff
                if forced.isdisjoint(diff):
                    lower += need
                    forced.update(diff)
                    if len(prefix)+lower > shortest:
                        return
        if branch is None:
            assert len(prefix) == shortest, ("shorter schedule", prefix)
            wins.add(prefix)
            return
        for x in sorted(branch):
            visit(tuple(sorted((*prefix, x))), tuple(t - (x in d) for d, t in
                                                    zip(constraints, needs, strict=True)))

    visit((), (g,)*len(constraints))
    return wins


def recipes(m, g):
    clean = [(1, m, 3*m+1, 4*m), (1, m, 3*m+1, 2*m+1), (4*m, 3*m+1, m, 2*m)]
    ordinary = {tuple(sorted(sum(c, ()))) for c in combinations_with_replacement(clean, g)}
    assert len(ordinary) == comb(g+2, 2)
    mixed = set()
    if g >= 2:
        for x in range(2, 4*m):
            if x in {m, m+1, 2*m, 2*m+1, 3*m, 3*m+1}:
                continue
            y = 2*m if x < 2*m else 2*m+1
            block = (1, 4*m, m, m, 3*m+1, 3*m+1, y, x)
            for c in combinations_with_replacement(clean, g-2):
                mixed.add(tuple(sorted(block+sum(c, ()))))
        assert len(mixed) == (4*m-8)*comb(g, 2)
    assert ordinary.isdisjoint(mixed)
    return ordinary, mixed


def words(groups, q):
    return [{sum((1 << i) for i, x in enumerate(q) if x in file) for file in group}
            for group in groups]


def check_all_words(groups, q, g):
    codes = words(groups, q)
    assert all((a ^ b).bit_count() >= g for u, v in combinations(codes, 2)
               for a, b in product(u, v))
    if g == 3:
        expansions = [{word ^ mask for word in code for mask in [0]+[1 << i for i in range(12)]}
                      for code in codes]
        assert all(u.isdisjoint(v) for u, v in combinations(expansions, 2))


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    for n in (4, 5, 6):
        m = 2**(n-2)
        groups = list(rows(n))
        assert len(groups) == 3 and all(len(set(r)) == 3*m for r in groups)
        core = requirements(groups)
        for g in (1, 2, 3):
            actual = search(core, g)
            basic, other = recipes(m, g)
            extra = actual - basic - other
            if n == 4 and g == 3:
                assert extra == {(1, 4, 4, 4, 6, 8, 9, 11, 13, 13, 13, 16)}
            else:
                assert not extra
            assert actual == basic | other | extra
            for q in actual:
                check_all_words(groups, q, g)
            print(n, "visits, distance", g, "total", len(actual),
                  "ordinary", len(basic), "mixed", len(other), "exceptions", len(extra), flush=True)
        rail = (1, 1, 4*m, 4*m, 2*m, 2*m+1, 2*m-1, 3*m+2)
        unit = (m, m, m, 3*m) + (3*m+1,)*4 + rail
        for g in range(1, 13):
            q = unit*(g//4) + (1, m, 3*m+1, 4*m)*(g%4)
            check_all_words(groups, q, g)
            assert q.count(m)+q.count(3*m+1) == 2*g-g//4


if __name__ == "__main__":
    main()
