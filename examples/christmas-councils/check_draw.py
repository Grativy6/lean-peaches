"""Generate hidden draws, then forget them. Python 3.10+, standard library."""
from collections import defaultdict
from itertools import product


def require(condition, *info):
    if not condition:
        raise AssertionError(info)


def generate(n, k, t):
    """The free positions choose any reply. Hide any ≤t reliable replies.

    Covered replies from free positions look just like voluntary blanks.
    """
    r = k+t+1
    rows = defaultdict(set)
    for first in range(n):
        picked = [(first+j) % n for j in range(r)]
        for free in product("YN?", repeat=k):
            for truth in "YN":
                for answers in product(("?", truth), repeat=t+1):
                    if truth not in answers:
                        continue
                    row = ["?"]*n
                    for name, mark in zip(picked, free + answers, strict=True):
                        row[name] = mark
                    rows["".join(row)].add((first, truth))
    return rows


def check(n, k, t):
    rows = generate(n, k, t)
    disputed = set()
    wide = n >= 2*(k+t)+1
    for row, histories in rows.items():
        if len({truth for _, truth in histories}) == 2:
            disputed.add(row)
        if wide:
            visible = [i for i, a in enumerate(row) if a != "?"]
            ends = [x for x in visible if all((x-y) % n <= k+t for y in visible)]
            require(len(ends) == 1, n, k, t, row, ends)
            x = ends[0]
            for i, truth in histories:
                require(k <= (x-i) % n <= k+t and row[x] == truth, n, k, t, row, i)
    require(bool(disputed) != wide, n, k, t)
    return rows, disputed


def main():
    cases = total = 0
    for k in range(1, 4):
        for t in range(4):
            for n in range(k+t+1, 2*(k+t)+4):
                rows, disputed = check(n, k, t)
                cases += 1
                total += len(rows)
                if k == t == 1 and n <= 7:
                    print(f"{n} names, 3 selected. {len(rows)} feasible boards, {len(disputed)} ambiguous.")
                    if n == 4:
                        require(rows["N?Y?"] == {(0, "Y"), (2, "N")}, "four names")
                    if n == 5:
                        require(rows["N?Y??"] == {(0, "Y")}, "five names")
    print("A no, C yes. Four names admit ABC and CDA. Five admit ABC alone.")
    print(f"{cases} ring settings, {total:,} feasible boards. Sharp bound and public choice passed.")


if __name__ == '__main__':
    main()
