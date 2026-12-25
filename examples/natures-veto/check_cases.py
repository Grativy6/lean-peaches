"""Exhaust all named histories through seven seats. Python 3.10+, standard library.

Y and N are visible votes. R is a refusal and L is an honest delay.
Each position names the same seat before and after erasing R and L to ?.
A matching vote needs no fault. A faulty voter who answers accurately
cannot add a possible truth when the fault budget is an upper bound.
"""
from collections import Counter, defaultdict
from itertools import product


def check(ok, *case):
    if not ok:
        raise AssertionError(case)


def histories(n):
    """Group by the actual board in seat order, before imposing any budget."""
    groups = defaultdict(list)
    for symbols in product("YNRL", repeat=n):
        row = "".join(symbols)
        groups[row.replace("R", "?").replace("L", "?")].append(
            (row, row.count("R"), row.count("L")))
    return groups


def worlds(row, k, s):
    """Assess a labeled transcript seat by seat, without the erased-board rule."""
    if row.count("L") > s:
        return ""
    return "".join(truth for truth in "YN"
                   if sum(x == "R" or x in "YN" and x != truth for x in row) <= k)


def example(board, k, s, expected, counts, no_identified=False):
    feasible = [(row, r, worlds(row, k, s))
                for row, r, _ in histories(len(board))[board] if worlds(row, k, s)]
    outcomes = {b for _, _, bs in feasible for b in bs}
    check(outcomes == set(expected) and {r for _, r, _ in feasible} == counts, board)
    if no_identified:
        for i, seat in enumerate(board):
            if seat == "?":
                check({row[i] for row, _, _ in feasible} == {"R", "L"}, board, i)
    print(f"{board}  k={k} s={s}  {len(feasible)} possible labelings, "
          f"refusals {sorted(counts)}, truth {expected}"
          + (", every blank admits either cause" if no_identified else ""))


def main():
    total = Counter()
    for n in range(8):
        groups = histories(n)
        check(len(groups) == 3**n and sum(map(len, groups.values())) == 4**n, n)
        total["histories"] += 4**n
        for k, s in product(range(n + 1), repeat=2):
            total["budgets"] += 1
            present, collisions, labeled_collisions = set(), set(), set()
            for board, hidden in groups.items():
                w = board.count("?")
                y, z = board.count("Y"), board.count("N")
                counts = {"Y": set(), "N": set()}
                actual = []
                for row, r, late in hidden:
                    bs = worlds(row, k, s)
                    actual.append((r, bs))
                    for b in bs:
                        counts[b].add(r)
                    if bs == "YN":
                        labeled_collisions.add(w)
                truths = "".join(b for b in "YN" if counts[b])
                context = (board, k, s)
                minimum = max(0, w - s)
                for b, wrong in (("Y", z), ("N", y)):
                    # An empty interval means this truth is impossible.
                    interval = set(range(minimum, min(w, k - wrong) + 1))
                    check(counts[b] == interval, "refusal interval", context, b)
                # A single labeling can support all truths of the erased board.
                check(all(bs == truths for r, bs in actual if r == minimum),
                      "fewest refusals preserve all possibilities", context)
                for r, bs in actual:
                    if bs:
                        decisive = max(y, z) + r > k
                        prediction = ("Y" if y > z else "N") if decisive else "YN"
                        check(bs == prediction, "one-bit certificate", context, r)
                if truths:
                    present.add(w)
                    forced = "Y" if y + minimum > k else "N" if z + minimum > k else "YN"
                    check(truths == forced, "forced decision", context)
                if truths == "YN":
                    collisions.add(w)
                    check(any(len(bs) == 1 for _, bs in actual) ==
                          (y != z and max(y, z) + w > k), "local benefit", context)
                    total["lost"] += sum(len(bs) == 1 for _, bs in actual)
                total[truths] += 1
                if s == n:
                    check(truths == ("Y" if z <= k else "") + ("N" if y <= k else ""),
                          "unbounded honest delays", context)
                if n > 2*k + s and truths:
                    check(truths == ("Y" if y > k else "N"), "k+1 yes rule", context)
            for w in range(n + 1):
                check((w in present) == (w <= k + s), "nonempty", n, k, s, w)
                check((w in collisions) == (n + abs(w - s) <= 2*k + s),
                      "fixed blank count", n, k, s, w)
                total["classes"] += 1
            check(collisions == labeled_collisions, "full labels at fixed w", n, k, s)
            check((not collisions) == (n > 2*k + s), "all boards", n, k, s)
            if s == n:
                check(n in collisions, "all late", n, k)
    print("Y = safe, N = unsafe, YN = both truths possible. R = refusal, L = late.")
    example("YY???", 2, 2, "Y", {1, 2}, True)
    example("YYN??", 2, 1, "Y", {1}, True)
    example("YYN?", 2, 1, "YN", {0, 1}, True)
    check(worlds("YYNR", 2, 1) == "Y" and worlds("YYNL", 2, 1) == "YN", "local loss")
    print("YYNR forces Y. YYNL allows YN. Both display YYN? at k=2, s=1.")
    print("Exhausted n=0..7 and k,s=0..n in seat order.")
    print(f"{total['histories']:,} distinct labeled histories, {total['budgets']:,} budget triples, "
          f"{total['classes']:,} fixed-blank classes.")
    print(f"Erased boards across budgets: {total['Y']:,} safe only, {total['N']:,} unsafe only, "
          f"{total['YN']:,} ambiguous, {total['']:,} impossible.")
    print(f"Erasing the labels lost a definite answer in {total['lost']:,} labeled cases across budgets.")
    print("The guarantee for every board in a class agreed with and without labels. All checks passed.")


if __name__ == "__main__":
    main()
