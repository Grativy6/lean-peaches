"""Independent exhaustive check of the release rule. Python 3.10+, no packages.

Each position names one authority. Y and N are votes, and a dash means
no reply by the cutoff. The two worlds have different correct votes.
Generate records by assigning behavior to each authority before comparing
them with the proposed counting rules.
"""

from itertools import product


def records_by_budget(n: int, truth: str) -> list[list[set[str]]]:
    """Return the records attainable with at most k faulty and s late, by budget."""
    # Each authority chooses one behavior. Faulty authorities may also tell
    # the truth. A missing vote may come from either of two disjoint causes.
    behavior = (
        (truth, 0, 0),  # accurate and on time
        ("-", 0, 1),    # accurate but late
        ("Y", 1, 0),    # faulty, sends yes
        ("N", 1, 0),    # faulty, sends no
        ("-", 1, 0),    # faulty, refuses
    )
    records = [[set() for _ in range(n + 1)] for _ in range(n + 2)]
    for choices in product(behavior, repeat=n):
        row = "".join(reply for reply, _, _ in choices)
        faulty = sum(f for _, f, _ in choices)
        late = sum(d for _, _, d in choices)
        records[faulty][late].add(row)

    # Turn exact behavior counts into upper budgets by taking unions.
    for k in range(n + 2):
        for s in range(n + 1):
            if k:
                records[k][s].update(records[k - 1][s])
            if s:
                records[k][s].update(records[k][s - 1])
    return records


def check(condition: bool, *case: object) -> None:
    if not condition:
        raise AssertionError(case)


def good_thresholds(n: int, safe: set[str], unsafe: set[str]) -> list[int]:
    """Try every distinct rule of the form 'release if yes count >= q'."""
    # q=0 always releases. All thresholds above n act like q=n+1.
    return [
        q for q in range(n + 2)
        if all(row.count("Y") >= q for row in safe)
        and all(row.count("Y") < q for row in unsafe)
    ]


def main() -> None:
    placements = rows = budgets = thresholds = 0
    for n in range(8):
        safe_by = records_by_budget(n, "Y")
        unsafe_by = records_by_budget(n, "N")
        placements += 2 * 5**n
        observed = ["".join(r) for r in product("YN-", repeat=n)]
        for k, s in product(range(n + 2), range(n + 1)):
            safe, unsafe = safe_by[k][s], unsafe_by[k][s]
            budgets += 1
            rows += len(observed)
            for row in observed:
                y, no, b = row.count("Y"), row.count("N"), row.count("-")
                check((row in safe) == (no <= k and no + b <= k + s),
                      "safe", n, k, s, row)
                check((row in unsafe) == (y <= k and y + b <= k + s),
                      "unsafe", n, k, s, row)

            same = safe & unsafe
            check(bool(same) == (n <= 2 * k + s), "overlap", n, k, s)
            # For b blanks, at least max(0, b-s) of the faulty seats
            # must be silent. Can the remaining seats split both ways?
            seen = {row.count("-") for row in same}
            for b in range(n + 1):
                spare = k - max(0, b - s)
                check((b in seen) == (n - b <= 2 * spare),
                      "overlap at fixed blank count", n, k, s, b)

            good = good_thresholds(n, safe, unsafe)
            thresholds += n + 2
            expected = [q for q in range(n + 2) if k < q and q + k + s <= n]
            check(good == expected, "thresholds", n, k, s, good, expected)
            check(bool(good) == (not same), "threshold suffices", n, k, s)
            if good:
                check(min(good) == k + 1, "minimum threshold", n, k, s)

            if (n, k, s) in {(0, 0, 0), (4, 2, 0), (5, 2, 0), (5, 2, 1)}:
                if same:
                    # Pick the common record with the fewest missing replies.
                    row = min(same, key=lambda x: (x.count("-"), x))
                    result = f"both worlds can produce {row or '(empty record)'}"
                else:
                    result = f"exact release thresholds {good}"
                print(f"n={n} k={k} s={s}   {result}")
    print("Checked n=0..7, k=0..n+1, s=0..n, q=0..n+1.")
    print(f"{placements:,} behavior assignments across both worlds.")
    print(f"{rows:,} labeled records across {budgets:,} budget triples.")
    print(f"{thresholds:,} threshold tests. All checks passed.")


if __name__ == "__main__":
    main()
