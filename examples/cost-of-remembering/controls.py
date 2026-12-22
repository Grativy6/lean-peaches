"""The Cost of Remembering — finite controls. Run with python3 controls.py.

Enumerate all labelled listeners with 1 or 2 IDs and 1, 2 or 3 states.
State 0 is initial, which loses no possible behaviour under relabelling.
Include unreachable states. Each table entry (next state, charge) is indexed
by the state *before* an offer and its ID. One episode, no resets.

For each table the checks cover all finite histories. Larger bit masks are
individual constructions only. The general bounds are proved in Lean.
"""

from itertools import product


def check(n, table):
    """Close the reachable product of the listener and two reference sets.

    The listener cannot read these sets. An ID can be unseen, offered but
    unpaid, or charged. Thus m * 3**n triples suffice even for unbounded
    histories. Equal triples have identical continuations.
    """
    pending = [(0, frozenset(), frozenset())]
    reached = set(pending)
    safe = first_only = True
    may_charge = False
    while pending:
        state, offered, paid = pending.pop()
        for i in range(n):
            dest, charge = table[state * n + i]
            if charge:
                may_charge = True
                if i in paid:
                    safe = False
            if charge != (i not in offered):
                first_only = False
            triple = (dest, offered | {i}, paid | {i} if charge else paid)
            if triple not in reached:
                reached.add(triple)
                pending.append(triple)
    if first_only and not safe:
        raise AssertionError(("FirstOnly implies AtMostOnce", n, table))
    return safe, may_charge, first_only


def regressions():
    # Rows are ordered by state, columns by ID (A, B).
    # Expected results are AtMostOnce, MayCharge, FirstOnly.
    cases = [
        ("silence", ((0, False), (0, False)), (True, False, False)),
        ("global once", ((1, True), (1, True),
                         (1, False), (1, False)), (True, True, False)),
        ("unreachable charge", ((0, False), (0, False),
                                (1, True), (1, True)), (True, False, False)),
        ("charge only the second offer", ((1, False), (1, False),
                                          (2, True), (2, True),
                                          (2, False), (2, False)), (True, True, False)),
        ("B reopens A", ((1, True), (0, False),
                         (1, False), (0, False)), (False, True, False)),
    ]
    for name, table, expected in cases:
        actual = check(2, table)
        if actual != expected:
            raise AssertionError((name, actual, expected))
    print(f"Named two-ID controls passed: {len(cases)}")

    # Compare the integer implementation with the independent set monitor.
    for n in range(9):
        table = [(state | (1 << i), not (state & (1 << i)))
                 for state in range(1 << n) for i in range(n)]
        actual = check(n, table)
        if actual != (True, n > 0, True):
            raise AssertionError(("bit mask", n, actual))
    print("Per-ID bit masks passed for 0 through 8 IDs.")

    # With the same next ID, any answer using only a count must agree.
    # Both singleton histories have one charge under FirstOnly.
    histories = [("A",), ("B",)]
    queries = {(len(set(h)), "A") for h in histories}
    required = ["A" not in h for h in histories]
    if len(queries) != 1 or required != [False, True]:
        raise AssertionError(("count collision", queries, required))
    print("Count 1, next A: decline after A, charge after B.")


def census(n, m):
    entries = list(product(range(m), (False, True)))
    total = safe = nontrivial = exact = 0
    for table in product(entries, repeat=n * m):
        ok, may_charge, first_only = check(n, table)
        total += 1
        safe += ok
        nontrivial += ok and may_charge
        exact += first_only
    if total != (2 * m) ** (n * m):
        raise AssertionError(("incomplete enumeration", n, m, total))
    exists = (safe > 0, nontrivial > 0, exact > 0)
    expected = (True, n > 0 and m >= 2, m >= 2**n)
    if exists != expected:
        raise AssertionError(("state bounds", n, m, exists, expected))
    print(f"IDs={n}  states={m}  tables={total}  AtMostOnce={safe}  "
          f"AtMostOnce+MayCharge={nontrivial}  FirstOnly={exact}")
    return total


if __name__ == "__main__":
    regressions()
    total = sum(census(n, m) for n in (1, 2) for m in (1, 2, 3))
    print(f"Passed: {total} labelled tables, start state 0.")
