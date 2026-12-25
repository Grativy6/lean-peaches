"""Independent finite checks for the hidden thumb. Python 3.10+, standard library.

A word records the actual history in named seat order. Y,N are visible replies.
R refused and L was honestly late. Lowercase y,n are replies that arrived
and were then covered. A hidden lie still costs a fault. All four causes
of absence become the same public symbol. Budgets are upper bounds.
"""
from collections import Counter, defaultdict
from itertools import product

LIMIT = 7
SAFE, UNSAFE, BOTH = 1, 2, 3
HIDE = str.maketrans("RLyn", "????")


def check(ok, *case):
    if not ok:
        raise AssertionError(case)


def costs(word):
    """Fault counts under each truth, delays, masks. Computed before projection."""
    votes = word.upper()
    refused = word.count("R")
    return (refused + votes.count("N"), refused + votes.count("Y"),
            word.count("L"), word.count("y") + word.count("n"))


def histories(n):
    """Keep all distinct cost vectors for each ordered public board."""
    rows = defaultdict(set)
    for symbols in product("YNRLyn", repeat=n):
        word = "".join(symbols)
        rows[word.translate(HIDE)].add(costs(word))
    check(len(rows) == 3**n, "number of boards", n)
    return rows


def possible(vectors, k, s, m):
    result = 0
    for under_safe, under_unsafe, delays, masks in vectors:
        if delays <= s and masks <= m:
            if under_safe <= k:
                result |= SAFE
            if under_unsafe <= k:
                result |= UNSAFE
    return result


def known_size(n, rows, counts):
    """Test each visible record before dropping seat identities."""
    anonymous = {}
    for k, s, m in product(range(n + 1), repeat=3):
        counts["settings"] += 1
        view = {}
        present, ties = set(), set()
        for board, vectors in rows.items():
            y, z, w = board.count("Y"), board.count("N"), board.count("?")
            actual = possible(vectors, k, s, m)
            f = max(0, w - s - m)
            expected = (SAFE if z + f <= k else 0) | (UNSAFE if y + f <= k else 0)
            check(actual == expected, "visible truths", board, k, s, m)
            check(view.setdefault((y, z), actual) == actual, "name order", board, k, s, m)
            counts[actual] += 1
            if actual:
                present.add(w)
                if actual == BOTH:
                    ties.add(w)
                else:
                    check(actual == (SAFE if y > z else UNSAFE), "majority", board, k, s, m)
                if n > 2*k + s + m:
                    check(actual == (SAFE if y > k else UNSAFE), "quorum", board, k, s, m)
        for w in range(n + 1):
            counts["slices"] += 1
            check((w in present) == (w <= k + s + m), "nonempty", n, k, s, m, w)
            check((w not in ties) == (n - w + 2*max(0, w-s-m) > 2*k),
                  "fixed blanks", n, k, s, m, w)
        check((not ties) == (n > 2*k + s + m), "all boards", n, k, s, m)
        anonymous[k, s, m] = view
    for (k, s, m), view in anonymous.items():
        check(view == anonymous[k, min(n, s + m), 0], "delay equivalence", n, k, s, m)
    return anonymous


def unknown_size(views):
    """Only timely visible vote counts survive. Selection allows a family of sizes.

    The union over all allowed sizes is calculated directly. Compare it to the
    smallest allowed panel large enough to seat everyone whose vote is visible.
    Bounds above a given panel's size have no more effect than its size.
    """
    cases = 0
    for k, s, m in product(range(LIMIT + 1), repeat=3):
        families = [((), {})]
        for n, catalog in enumerate(views):
            new = catalog[min(k, n), min(s, n), min(m, n)]
            added = []
            for lower, prior in families:
                family = lower + (n,)
                merged = {pair: truth | prior.get(pair, 0) for pair, truth in new.items()}
                # Every pair occurring syntactically on a smaller board is already
                # in prior, including the pairs that have no possible truth there.
                check(all(merged[pair] == truth for pair, truth in prior.items()),
                      "smallest compatible size", family, k, s, m)
                check((BOTH not in merged.values()) == (family[0] > 2*k + s + m),
                      "size family", family, k, s, m)
                added.append((family, merged))
                cases += 1
            families.extend(added)
    return cases


def main():
    counts, views = Counter(), []
    for n in range(LIMIT + 1):
        rows = histories(n)
        counts["histories"] += 6**n
        views.append(known_size(n, rows, counts))
    families = unknown_size(views)

    check(costs("y") == (0, 1, 0, 1) and costs("n") == (1, 0, 0, 1), "hidden lies")
    check(views[5][2, 1, 0][2, 1] == SAFE, "two genuine blanks")
    check(views[5][2, 1, 1][2, 1] == BOTH, "thumb creates ambiguity")
    for word, truth in [("YYNRL", SAFE), ("YYNnL", UNSAFE)]:
        check(word.translate(HIDE) == "YYN??" and possible([costs(word)], 2, 1, 1) & truth,
              "five-seat witnesses", word)
    check(views[6][2, 1, 1][2, 1] == SAFE, "larger roster")
    for word, truth in [("YYNNyL", SAFE), ("YYNNnL", UNSAFE)]:
        check(word.translate(HIDE) == "YYNN??" and possible([costs(word)], 2, 1, 1) == truth,
              "six-seat witnesses", word)
    seven = rows if LIMIT == 7 else histories(7)
    for board, vectors in seven.items():
        truth = possible(vectors, 2, 1, 1)
        check(not truth or truth == (SAFE if board.count("Y") >= 3 else UNSAFE),
              "seven-seat boundary", board)

    print("Y,N vote. R refuses. L is late. Lowercase y,n are covered votes.")
    print("YYN?? with k=2, s=1 forces safe at m=0. At m=1 both YYNRL (safe) and YYNnL (unsafe) fit.")
    print("At k=2, s=1, m=1 the visible replies YYN allow both truths at n=5 but only safe at n=6.")
    print("At n=6 the histories YYNNyL and YYNNnL give YYNN?? under opposite truths.")
    print(f"At n=7 all {len(seven):,} boards checked for those budgets. Release exactly at three or more visible yes votes.")
    print(f"Exhaustive sweep of n=0..{LIMIT}, k,s,m=0..n.")
    print(f"{counts['histories']:,} named histories, {counts['settings']:,} budget settings, "
          f"{counts['slices']:,} fixed-blank classes.")
    print(f"Board and budget pairs included {counts[SAFE]:,} safe only, {counts[UNSAFE]:,} unsafe only, "
          f"{counts[BOTH]:,} ambiguous and {counts[0]:,} impossible.")
    print(f"{families:,} nonempty size-family and budget combinations with k,s,m=0..{LIMIT}.")
    print("All checks passed.")


if __name__ == "__main__":
    main()
