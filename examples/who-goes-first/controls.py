#!/usr/bin/env python3
"""Finite controls for a three-wording experiment. Python 3.8+, standard library.

R = Read, T = Trained on, W = Was. Score one feature at a time. One example is
continuity (0 absent, 1 present). A table assigns one answer to every nonempty prefix with no repeat.
Fix the starting state and randomness. Longer prefixes may encode arbitrary
effects of the prior conversation. Counts have no probabilistic interpretation.

Use --details to see the observed runs, candidate fresh triples in R,T,W order,
and the number of compatible full tables under each of four familiar rules.
"""

from collections import Counter, defaultdict
from itertools import permutations, product
import sys


def relations(k):
    """All possible sets of permitted (fresh, later) pairs on k labels."""
    pairs = list(product(range(k), repeat=2))
    for bits in product((False, True), repeat=len(pairs)):
        yield frozenset(p for p, keep in zip(pairs, bits) if keep)


def check_relations(k):
    laws = list(relations(k))
    all_pairs = frozenset(product(range(k), repeat=2))
    assert len(laws) == len(set(laws)) == 2 ** (k * k)

    def answers(rule, y):
        return {x for x, observed in rule if observed == y}

    for y in range(k):
        counts = Counter(len(answers(rule, y)) for rule in laws)
        assert counts == ({0: 4, 1: 8, 2: 4} if k == 2 else
                          {0: 64, 1: 192, 2: 192, 3: 64})
        # Larger sets mean weaker restrictions. A missing column proves nothing.
        exact = [r for r in laws if len(answers(r, y)) == 1]
        maximal = {r for r in exact if not any(r < s for s in exact)}
        assert len(maximal) == k
        assert frozenset().union(*maximal) == all_pairs
        assert not any(all(r <= s for r in exact) for s in exact)
        for x in range(k):
            force_x = [r for r in exact if answers(r, y) == {x}]
            weakest = all_pairs.difference((other, y) for other in range(k) if other != x)
            assert weakest in maximal and weakest in force_x
            assert all(r <= weakest for r in force_x)
    total = [r for r in laws if all(len(answers(r, y)) == 1 for y in range(k))]
    onto = [r for r in total if len({x for x, _ in r}) == k]
    assert len(total) == k ** k and len(onto) == (2 if k == 2 else 6)
    print(f"{k} labels, {len(laws)} relations. For each later label, "
          f"{counts[1]} identify a fresh value, {len(maximal)} are maximal.")
    print(f"All later labels supported and identified by {len(total)} relations. "
          f"{len(onto)} also allow every fresh value.")


NAMES = "RTW"
ORDERS = tuple(map("".join, permutations(NAMES)))
PREFIXES = tuple("".join(p) for n in range(1, 4) for p in permutations(NAMES, n))
TRIPLES = tuple(product((0, 1), repeat=3))
RULES = tuple(relations(2))
ANY = frozenset(product((0, 1), repeat=2))
MAIN = {"free": ANY, "no suppression": ANY - {(1, 0)},
        "no promotion": ANY - {(0, 1)}, "stable": ANY - {(0, 1), (1, 0)}}


def pack(cells):
    return sum(bit << i for i, bit in enumerate(cells))


def enumerate_tables():
    """Count actual tables before making any local prediction about candidates."""
    counts = defaultdict(Counter)
    worlds = {name: [] for name in MAIN}
    pure_effects = Counter()
    for values in product((0, 1), repeat=len(PREFIXES)):
        h = dict(zip(PREFIXES, values))
        fresh = tuple(h[name] for name in NAMES)
        used = {(h[p[-1]], h[p]) for p in PREFIXES if len(p) > 1}
        legal = [r for r in RULES if used <= r]
        # Compare the two permutations with the same final wording.
        swap_ok = all(h[a + b + c] == h[b + a + c] for a, b, c in ORDERS)
        singles_ok = all(h[a + b] == h[b] for a, b in permutations(NAMES, 2))
        full_stability = all(h[p] == h[p[-1]] for p in PREFIXES)
        facts = (pack(values), fresh, swap_ok, full_stability)
        for name, r in MAIN.items():
            if used <= r:
                worlds[name].append(facts)
                if singles_ok and not swap_ok:
                    pure_effects[name] += 1
        for order in ORDERS:
            observed = h[order[:1]], h[order[:2]], h[order]
            for r in legal:
                counts[order, observed, r][fresh] += 1
    return counts, worlds, pure_effects


def determined(worlds, mask):
    """Two admissible tables with one observation and opposite answers
    disprove determination. Track all three questions in one pass.
    """
    representatives = {}
    firsts = swaps = stable = True
    for row, fresh, swap_ok, full_stability in worlds:
        key = row & mask
        if key in representatives:
            f, s, t = representatives[key]
            if f != fresh:
                firsts = False
            if s != swap_ok:
                swaps = False
            if t != full_stability:
                stable = False
            if not (firsts or swaps or stable):
                break
        else:
            representatives[key] = fresh, swap_ok, full_stability
    return firsts, swaps, stable


def check_subsets(worlds, pure_effects):
    """Each selected experiment starts from the same initial state."""
    counts = {name: Counter() for name in MAIN}
    for flags in product((0, 1), repeat=len(ORDERS)):
        selected = [o for o, take in zip(ORDERS, flags) if take]
        visible = {o[:n] for o in selected for n in (1, 2, 3)}
        mask = pack(p in visible for p in PREFIXES)
        all_firsts = set(NAMES) == {o[0] for o in selected}
        all_orders = len(selected) == 6
        for name, tables in worlds.items():
            answers = determined(tables, mask)
            expected = ((bool(selected), True, True) if name == "stable" else
                        (all_firsts, all_orders, all_orders))
            assert answers == expected, (name, selected, answers, expected)
            counts[name].update(dict(zip(("fresh", "swap", "stable"), answers)))
            if answers[0]:
                counts[name][len(selected)] += 1
    assert [pure_effects[name] for name in MAIN] == [448, 98, 98, 0]
    print("Determining subsets out of 64 for fresh triples, joint swap invariance, full stability")
    for name, count in counts.items():
        totals = [count[t] for t in ("fresh", "swap", "stable")]
        assert totals == ([63, 64, 64] if name == "stable" else [27, 1, 1])
        if name != "stable":
            assert [count[n] for n in range(3, 7)] == [8, 12, 6, 1]
        print(" ", name, *totals)
    print("Tables with every single primer neutral but some swapped pair changing a tag")
    for name in MAIN:
        print(" ", name, pure_effects[name])


def predict(order, observed, rule):
    """Separate count. Each wording ends four longer prefixes.
    A measured later response fixes one of these four for its wording.
    """
    result = Counter()
    degree = [sum((x, b) in rule for b in (0, 1)) for x in (0, 1)]
    for fresh in TRIPLES:
        x, y, z = (fresh[NAMES.index(c)] for c in order)
        if x == observed[0] and (y, observed[1]) in rule and (z, observed[2]) in rule:
            ways = degree[x] ** 4 * degree[y] ** 3 * degree[z] ** 3
            if ways:
                result[fresh] = ways
    return result


def digits(values):
    return "".join(map(str, values))


def check_tables(details):
    assert len(PREFIXES) == 15 and len(ORDERS) == 6
    counts, worlds, pure_effects = enumerate_tables()
    if details:
        print("Order / observed in that order / rule / fresh candidates in RTW order / tables")
    for order in ORDERS:
        for observed in TRIPLES:
            for r in RULES:
                assert counts[order, observed, r] == predict(order, observed, r)
            ones = sum(observed[1:])
            for (name, r), n in zip(MAIN.items(), (4, 2 ** ones, 2 ** (2 - ones), 1)):
                actual = counts[order, observed, r]
                assert len(actual) == n
                if details:
                    print(order, digits(observed), name, *sorted(map(digits, actual)),
                          "/", sum(actual.values()))
        totals = [sum(sum(counts[order, tags, r].values()) for tags in TRIPLES)
                  for r in MAIN.values()]
        assert totals == [32768, 4913, 4913, 8]
    print("All 32,768 binary tables checked across 6 orders, 8 observed triples and 16 rules.")
    print("Compatible tables by rule before observing any answers")
    for name, n in zip(MAIN, totals):
        print(f"  {name}  {n}")
    print("Fresh triples per observation with k presences among the last two")
    print("  free 4, no suppression 2^k, no promotion 2^(2-k), stable 1.")
    check_subsets(worlds, pure_effects)


def check_profiles():
    """Four independent yes/no features per profile. Count additions as set gains."""
    features = range(4)
    profiles = [frozenset(i for i, present in enumerate(bits) if present)
                for bits in product((False, True), repeat=4)]
    assert len(set(profiles)) == 16
    for a, b, c in product(profiles, repeat=3):
        via = len(b - a) + len(c - b)
        direct = len(c - a)
        restored = sum((i in a) == (i in c) != (i in b) for i in features)
        assert via == direct + restored
        if a <= c:
            assert (via == direct) == (a <= b <= c)
    intervals = 0
    for core, c in product(profiles, repeat=2):
        if core <= c:
            intervals += 1
            gains = {len(c - a) for a in profiles if core <= a <= c}
            assert gains == set(range(len(c - core) + 1))
    assert intervals == 81
    print("Four features. Checked the detour identity on 4,096 triples and all 81 gain intervals.")


def partial_knowledge():
    profiles = [frozenset(i for i in range(4) if m & (1 << i)) for m in range(16)]
    cases = 0
    for w in profiles:
        for high in profiles:
            for low in profiles:
                if low <= high <= w:
                    gains = {len(w - r) for r in profiles if low <= r <= high}
                    assert gains == set(range(len(w - high), len(w - low) + 1))
                    assert (len(gains) == 1) == (low == high)
                    cases += 1
    assert cases == 256
    print("All 256 lower-bound, upper-bound and final-profile triples checked.")


def check_delayed():
    profiles = [frozenset(i for i in range(4) if m & (1 << i)) for m in range(16)]
    plus = minus = 0
    for core, w, d in product(profiles, repeat=3):
        if not core <= w:
            continue
        if core <= d:
            plus += 1
            gains = {len(w - a) for a in profiles if core <= a <= w and a <= d}
            assert gains == set(range(len(w - d), len(w - core) + 1))
        if d <= w:
            minus += 1
            gains = {len(w - a) for a in profiles if core <= a <= w and d <= a}
            assert gains == set(range(len(w - (core | d)) + 1))
    assert plus == minus == 625
    print("Delayed Read. Checked 625 compatible cases for each direction of carryover.")


if __name__ == "__main__":
    if not __debug__:
        sys.exit("Run without -O to enable assertions.")
    if sys.argv[1:] not in ([], ["--details"]):
        sys.exit("Usage: python3 controls.py [--details]")
    check_relations(2)
    check_relations(3)
    check_tables("--details" in sys.argv)
    check_profiles()
    partial_knowledge()
    check_delayed()
