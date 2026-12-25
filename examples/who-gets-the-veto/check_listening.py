"""Independent small cases for Council.lean and Separation.lean, Python 3.10+.

Each character position identifies one authority. Y and N are recorded
answers. A dash in a final record costs one fault. In a prefix it may
also stand for an answer still in transit. There is no cutoff here.
"""

from itertools import product


def check(condition: bool, *case: object) -> None:
    if not condition:
        raise AssertionError(case)


def by_budget(cost: dict[str, int], n: int) -> list[set[str]]:
    return [{v for v, spent in cost.items() if spent <= k} for k in range(n + 2)]


def finals(profile: str) -> dict[str, int]:
    """Enumerate behavior choices, retaining the cheapest way to get each row."""
    choices = [[(vote, 0), ("Y", 1), ("N", 1), ("-", 1)] for vote in profile]
    costs = {}
    for assignment in product(*choices):
        row = "".join(v for v, _ in assignment)
        cost = sum(c for _, c in assignment)
        costs[row] = min(costs.get(row, cost), cost)
    return costs


def prefixes(final: dict[str, int]) -> dict[str, int]:
    """Any subset of responders can be first, in any order.

    We keep every identity, as in Lean's fixed-order board. A single
    common prefix can use the same arrival order in either world.
    """
    costs = {}
    for row, cost in final.items():
        for snapshot in product(*(("-", v) if v != "-" else ("-",) for v in row)):
            prefix = "".join(snapshot)
            costs[prefix] = min(costs.get(prefix, cost), cost)
    return costs


def listen(v: str, k: int) -> str:
    if v.count("Y") >= k + 1:
        return "Y"
    if v.count("N") >= k + 1:
        return "N"
    return "-"


def check_listening() -> None:
    snapshots = tests = budgets = 0
    for n in range(8):
        full = {b: finals(b * n) for b in "YN"}
        final = {b: by_budget(full[b], n) for b in "YN"}
        partial = {b: by_budget(prefixes(full[b]), n) for b in "YN"}
        for k in range(n + 2):
            budgets += 1
            safe, unsafe = partial["Y"][k], partial["N"][k]
            snapshots += len(safe | unsafe)
            for v in safe | unsafe:
                decision = listen(v, k)
                # An answer must be right in every possible world.
                check(v not in safe or decision != "N", "false veto", k, v)
                check(v not in unsafe or decision != "Y", "false release", k, v)
                check((decision == "-") == (v in safe and v in unsafe),
                      "wait precisely on shared prefixes", k, v)

            complete = all(listen(v, k) == b for b in "YN" for v in final[b][k])
            check(complete == (2 * k < n), "eventual decision", n, k)

            # A fixed m needs enough actual replies in every terminal run
            # AND disjoint sets of possible first-m observations.
            minimum = min(n - v.count("-") for b in "YN" for v in final[b][k])
            collisions = {n - v.count("-") for v in safe & unsafe}
            good = []
            for m in range(n + 2):
                tests += 1
                works = m <= minimum and m not in collisions
                check(works == (2 * k < m and m + k <= n), "first m", n, k, m)
                if works:
                    good.append(m)
            check(bool(good) == (3 * k < n), "some fixed m", n, k)
            if (n, k) in {(0, 0), (5, 2), (6, 2), (7, 2)}:
                print(f"n={n} k={k}   listener always finishes={complete}   valid m={good}")
    print(f"{snapshots:,} feasible named snapshots over {budgets} (n,k) budgets.")
    print(f"{tests:,} fixed-count tests with n=0..7 and k,m=0..n+1.")


def check_profiles() -> None:
    # Here a profile is the vector of honest assessments. It need not
    # be unanimous. Test overlap directly, including unequal budgets.
    tests = 0
    for n in range(6):
        profiles = ["".join(v) for v in product("YN", repeat=n)]
        rows = {x: by_budget(finals(x), n) for x in profiles}
        for x, y in product(profiles, repeat=2):
            apart = sum(i != j for i, j in zip(x, y))
            for a, b in product(range(n + 2), repeat=2):
                overlap = not rows[x][a].isdisjoint(rows[y][b])
                check(overlap == (apart <= a + b), "profile overlap", x, y, a, b)
                tests += 1

    # These two examples are the named profiles in Separation.lean.
    collision = "NYYYY"
    check(all(finals(x)[collision] <= 1 for x in ("YYYYY", "NNYYY")),
          "two warnings masked")
    left, right = "YYYNNN", "NNNYYY"
    a, b = by_budget(finals(left), 6)[2], by_budget(finals(right), 6)[2]
    check(a.isdisjoint(b) and sorted(left) == sorted(right), "names matter")
    print(f"{tests:,} named profile-pair budget tests for n=0..5.")
    print("YYYYY and NNYYY both allow NYYYY with one fault.")
    print("YYYNNN and NNNYYY have equal tallies and no shared record with two faults.")


def main() -> None:
    check_listening()
    check_profiles()
    print("All listening and profile checks passed.")


if __name__ == "__main__":
    main()
