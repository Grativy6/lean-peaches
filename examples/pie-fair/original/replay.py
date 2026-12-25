"""Exhaustively group ledgers by posted signs. Python 3, standard library only."""
from argparse import ArgumentParser
from collections import defaultdict
from itertools import combinations, product
from pathlib import Path
from subprocess import run


def ledgers(n, total):
    """All weak compositions via stars and bars, including zeros."""
    for bars in combinations(range(total + n - 1), n - 1):
        cuts = (-1, *bars, total + n - 1)
        yield tuple(b - a - 1 for a, b in zip(cuts, cuts[1:]))


def board(x):
    return tuple(a + b for a, b in zip(x, x[1:] + x[:1]))


def check():
    reference = {}
    first = None
    nrows = 0
    for n in range(3, 9):
        groups = defaultdict(list)
        for total in range(11):
            for x in ledgers(n, total):
                groups[board(x)].append(x)
                nrows += 1
        # The board sums to twice the ledger total, so no group is cut short.
        for signs, group in groups.items():
            count = len(group)
            for x in group:
                expected = 1 if n % 2 else min(x[::2]) + min(x[1::2]) + 1
                assert count == expected, (signs, group)
            for i in range(n):
                values = {x[i] for x in group}
                assert len(values) == count == max(values) - min(values) + 1
                for j in range(i):
                    totals = {x[i] + x[j] for x in group}
                    assert len(totals) == (1 if (i-j) % 2 else count)
            starts = [x[0] for x in group]
            reference[signs] = f"{min(starts)} {max(starts)}"
            if first is None and not n % 2 and count == 1 and min(signs) > 0:
                first = n, sum(group[0]), signs, group[0]
    assert first[:2] == (6, 4)
    print(f"{nrows:,} ledgers, {len(reference):,} distinct valid boards.")
    print(f"First even singleton with all signs positive: {first[2]} from {first[3]}.")
    # Every valid board in this box has at most 6*3/2 = 9 pies, already covered.
    for n in range(3, 7):
        for signs in product(range(4), repeat=n):
            reference.setdefault(signs, "impossible")
    print(f"{sum(v == 'impossible' for v in reference.values()):,} impossible boards included.")
    return reference


def crosscheck(lean, reference):
    source = Path(__file__).with_name("PieFair.lean")
    cases = "".join(" ".join(map(str, signs)) + "\n" for signs in reference)
    result = run([lean, "--run", str(source), "--batch"], input=cases, text=True,
                 stdout=-1, check=True)
    lines = result.stdout.splitlines()
    assert len(lines) == len(reference), (len(lines), len(reference), lines[:4])
    for (signs, expected), answer in zip(reference.items(), lines):
        assert answer == expected, (signs, expected, answer)
    print(f"Lean agrees on all {len(reference):,} boards.")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--lean", nargs="?", const="lean", help="also run the Lean decoder")
    args = parser.parse_args()
    answers = check()
    if args.lean:
        crosscheck(args.lean, answers)
