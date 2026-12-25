"""Replay finite cases directly from the meter readings with Python 3.10+."""
from collections import Counter
from functools import cache
from itertools import product
from math import gcd


def labels():
    maps = 0
    for n in range(5):
        for outputs in product(range(3), repeat=n):
            maps += 1
            tied = max(Counter(outputs).values(), default=0)
            for k in range(5):
                # Look for a collision-free table of (output, label) pairs.
                possible = any(len(set(zip(outputs, code))) == n
                               for code in product(range(k), repeat=n))
                assert possible == (tied <= k), (outputs, k)
    grids = 0
    for n, g in product(range(33), range(1, 33)):
        pairs = [divmod(i, g) for i in range(n)]
        assert [q * g + r for q, r in pairs] == list(range(n))
        for b in range(6):
            messages = {(q, r % (1 << b)) for q, r in pairs}
            assert (len(messages) == n) == (min(n, g) <= 1 << b), (n, g, b)
        grids += 1
    print(f"TheLastMeter    {maps} maps to three outputs, 0–4 inputs and 0–4 labels.")
    print(f"                {grids:,} grids with N = 0–32 and g = 1–32, each at 0–5 bits.")


def fixed_schedules():
    # One bit per tick in the base trace and two per tick in the mark trace.
    # Store the three bit planes separately so one mask selects all three.
    def sweep(i):
        return [(i + t) // 16 for t in range(16)]

    def plane(xs, b):
        return sum(((x >> b) & 1) << t for t, x in enumerate(xs))

    known, paired = [], []
    for p, i in product(range(16), repeat=2):
        base, mark = sweep(p), sweep(p + i)
        assert sum(mark) - sum(base) == i
        if p == 0:
            assert next((t for t, q in enumerate(mark) if q), 16) == 16 - i
            known.append(plane(mark, 0))
        paired.append((plane(base, 0), plane(mark, 0), plane(mark, 1), i))

    def separates(mask):
        seen = {}
        for base, low, high, i in paired:
            key = (base & mask, low & mask, high & mask)
            if seen.setdefault(key, i) != i:
                return False
        return True

    known_ok = [m for m in range(1 << 16) if len({x & m for x in known}) == 16]
    paired_ok = [m for m in range(1 << 16) if separates(m)]
    assert known_ok == [0xfffe, 0xffff] and paired_ok == [0xffff]
    print("TheMovingShadow All 65,536 phase subsets for N = 16 in each fixed experiment.")
    print("                Known start needs phases 1–15. Paired unknown start needs 0–15.")


def adaptive():
    # Search every possible next tick. Each observed bin defines a separate
    # continuation. A subtree with q readings left can have at most 2^q leaves.
    @cache
    def possible(marks, start, end, q):
        if len(marks) <= 1:
            return True
        if len(marks) > 2 ** q:
            return False
        for t in range(start, end + 1):
            groups = {}
            for i in marks:
                groups.setdefault((i + t) // 16, []).append(i)
            if all(possible(tuple(xs), t + 1, end, q - 1) for xs in groups.values()):
                return True
        return False

    marks = tuple(range(16))
    assert not possible(marks, 0, 48, 4)
    assert possible(marks, 0, 49, 4)
    print("                Four adaptive samples at increasing ticks first suffice by tick 49.")


def tape(n, s, i, length):
    return tuple((i + s * k) // n for k in range(length))


def strides():
    grids = starts = 0
    for n, s in product(range(1, 25), range(33)):
        d = gcd(s, n)
        m = n // d
        assert sorted(s * k % n for k in range(m)) == list(range(0, n, d))
        base = sum(tape(n, s, 0, m))
        classes = {}
        for i in range(n):
            xs = tape(n, s, i, 3 * m)
            block = sum(reversed(xs[:m])) - base
            assert block == i // d and d * block + i % d == i
            classes.setdefault(xs, []).append(i)
        assert list(classes.values()) == [list(range(j, j + d)) for j in range(0, n, d)]
        grids += 1
        if n <= 8:
            needed = {r % d for r in range(1, n)}
            for mask in range(1 << n):
                offsets = [a for a in range(n) if mask >> a & 1]
                times = [a + k * s for a in offsets for k in range(m)]
                records = {tuple((i + t) // n for t in times) for i in range(n)}
                assert (len(records) == n) == (needed <= {a % d for a in offsets}), (n, s, mask)
                starts += 1
    assert sum(tape(16, 3, 11, 16)) == 26 and sum(tape(16, 3, 0, 16)) == 15
    assert tape(16, 4, 8, 4) == tape(16, 4, 11, 4)
    print(f"EveryThirdTick  {grids} grids with N = 1–24 and stride 0–32 over three orbits.")
    print(f"                {starts:,} start sets for N = 1–8 and stride 0–32.")
    print("                At N = 16 stride 3 gives 26 − 15 = 11. Stride 4 ties floors 8 and 11.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions to run the finite checks.")
    labels()
    fixed_schedules()
    adaptive()
    strides()
    print("PASS")
