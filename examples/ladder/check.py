"""Check the ladder criterion against actual subset sums and the earlier multiset search."""
from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path
from runpy import run_path


def ladder(n, word):
    """The linear tests in Windows.lean, for fixed schedules of length 4g."""
    m = 2**(n-2)
    if not word or len(word) % 4 or min(word) < 1 or max(word) > 4*m:
        return False
    g = len(word)//4
    c = Counter(word)
    lo = sum(c[x] for x in range(2, m)) + sum(c[x] for x in range(m+2, 2*m))
    hi = sum(c[x] for x in range(2*m+2, 3*m)) + sum(c[x] for x in range(3*m+2, 4*m))
    if not (g == c[1]+c[2*m]+hi == c[4*m]+c[2*m+1]+lo == c[m]+c[3*m] == c[3*m+1]+c[m+1]):
        return False
    if c[2*m] < lo or c[2*m+1] < hi:
        return False
    if c[m] + min(c[2*m-1], c[3*m+2]) < g or c[3*m+1] + min(c[2*m+2], c[m-1]) < g:
        return False
    demand = g-c[1]-c[4*m]
    for t in range(m+1, 2*m-1):
        if min(c[t]+c[t+1], c[t+m+1]+c[t+m+2], c[t]+c[t+m+2]) < demand:
            return False
    return True


def pattern(m):
    span = 2*m-5
    return ([m, 3*m+1]*span + [1, 4*m]*(m-3) + [2*m, 2*m+1]*((m-2)//2)
            + list(range(m+2, 2*m, 2)) + list(range(2*m+3, 3*m+1, 2)))


def plan(m, g):
    rounds, rest = divmod(g, 2*m-5)
    return pattern(m)*rounds + [1, m, 3*m+1, 2*m+1]*rest


def all_differences(n):
    m = 2**(n-2)
    base = [2**i for i in range(n)]
    groups = []
    for weights in ([2, 3, *base[2:]], [*base[:-2], m+1, 2*m+1], [*base[:-1], 2*m+2]):
        sums = [0]
        for w in weights:
            sums += [x+w for x in sums]
        assert len(set(sums)) == len(sums) == 4*m and sum(weights) == 4*m+1
        sums.sort()
        files = [set(sums[:k]+sums[k+m+1:]) for k in range(3*m)]
        assert all(len(f) == 3*m-1 for f in files)
        groups.append(files)
    out = [x ^ y for a, b in combinations(groups, 2) for x, y in product(a, b)]
    assert len(out) == 27*m*m
    return out


def compare(n):
    m = 2**(n-2)
    span = 2*m-5
    diffs = all_differences(n)
    for g in sorted(set([1, 2, 3, 4, span-1, span, span+1, 2*span-1, 2*span])):
        q = plan(m, g)
        c = Counter(q)
        assert len(q) == 4*g and c[1]+c[4*m] == g-g//span
        assert ladder(n, q)
        assert min(sum(c[x] for x in s) for s in diffs) == g
    q = pattern(m)
    c = Counter(q)
    # Moving one position changes the distance of any given pair by at most one.
    # Only pairs already at the minimum can fall below it.
    tight = [s for s in diffs if sum(c[x] for x in s) == span]
    tested = 0
    moves = set()
    unchanged = set()
    for old in sorted(c):
        changed = q.copy()
        changed.remove(old)
        for new in range(4*m+2):
            allowed = all(old not in s or new in s for s in tight)
            assert ladder(n, changed+[new]) == allowed, (n, old, new)
            tested += 1
            if allowed:
                (unchanged if new == old else moves).add((old, new))
    assert tested == len(c)*(4*m+2)
    assert unchanged == {(x, x) for x in c}
    expected = {(x, 4*m) for x in range(m+2, 2*m, 2)} | {(x, 1) for x in range(2*m+3, 3*m+1, 2)}
    assert moves == expected
    # Check the actual minimum again on the full set of pairs for each real move.
    for old, new in moves:
        alt = c.copy()
        alt[old] -= 1
        alt[new] += 1
        assert alt[1]+alt[4*m] == span
        assert min(sum(alt[x] for x in s) for s in diffs) == span
    moved = q.copy()
    moved[moved.index(m+2)] = 2
    lost = Counter(moved)
    assert min(sum(lost[x] for x in s) for s in diffs) == span-1
    print(n, "visits", len(diffs), "pairs", tested, "trials", len(unchanged), "unchanged",
          len(moves), "other reliable moves", tested-len(unchanged)-len(moves), "failures")
    if n == 6:
        print("Reliable changes", sorted(moves))


def census(n, previous):
    m = 2**(n-2)
    actual = previous["search"](previous["requirements"](list(previous["rows"](n))), 4)
    basic, single = previous["recipes"](m, 4)
    _, earlier = previous["recipes"](m, 2)
    double = {tuple(sorted(u+v)) for u,v in combinations_with_replacement(earlier, 2)}
    relay = ([m]*3 + [3*m] + [3*m+1]*4 + [1, 1, 4*m, 4*m, 2*m, 2*m+1, 2*m-1, 3*m+2])
    last = {tuple(sorted(relay)), tuple(sorted(4*m+1-x for x in relay))}
    known = basic | single | double | last
    assert len(known) == 15 + 6*(4*m-8) + (4*m-8)*(4*m-7)//2 + 2
    assert known <= actual
    if n == 4:
        more = {tuple(sorted(pattern(m)+list(q))) for q in [(1,m,3*m+1,2*m+1), (4*m,3*m+1,m,2*m)]}
        assert actual-known == more
    else:
        assert known == actual
    for q in actual:
        assert ladder(n, q)
    print(n, "visits", len(actual), "optima,", len(actual-known), "outside the earlier pieces")


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    previous = run_path(str(Path(__file__).resolve().parents[1]/"mixed"/"check.py"))
    for n in (4, 5, 6):
        census(n, previous)
    for n in (4, 5, 6, 7):
        compare(n)


if __name__ == "__main__":
    main()
