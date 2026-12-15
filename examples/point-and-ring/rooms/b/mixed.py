"""Reproduce the two-tone examples with integer arithmetic on the triangular lattice.

The exact rank tests are finite controls. The adjacent note gives the general proof.
"""
import argparse
from functools import lru_cache
from hashlib import sha256
from itertools import combinations
import json
from math import cos, gcd, pi, sin, sqrt
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ZERO = (0, 0)
ONE = (1, 0)
ETA = (0, 1)
NUM = (3, 5)     # 7 times the normalized lattice direction
GOLD = pi*(3-sqrt(5))


def check(test, what):
    if not test:
        raise ArithmeticError(what)


def mul(x, y):
    # eta^2 = eta - 1
    a, b = x
    c, d = y
    return (a*c-b*d, a*d+b*c+b*d)


def subtract(x, y):
    return (x[0]-y[0], x[1]-y[1])


def conjugate(x):
    return (x[0]+x[1], -x[1])


def norm(x):
    a, b = x
    return a*a+a*b+b*b


@lru_cache(None)
def power(x, m):
    if m == 0:
        return ONE
    if m < 0:
        return power(conjugate(x), -m)
    return mul(x, power(x, m-1))


def frequency(p, k, cap, radius):
    # On |p|=radius, negative frequencies use conjugation. Scale each
    # row by radius^cap to keep every component integral.
    return mul(power(p, k), (radius**(cap-abs(k)), 0))


def rank(rows):
    # Fraction-free elimination over Q(eta). No numerical tolerance.
    a = [row.copy() for row in rows]
    r = 0
    for col in range(len(a[0])):
        pivot = next((i for i in range(r, len(a)) if a[i][col] != ZERO), None)
        if pivot is None:
            continue
        a[r], a[pivot] = a[pivot], a[r]
        for i in range(r+1, len(a)):
            t = a[i][col]
            if t == ZERO:
                continue
            row = [subtract(mul(a[r][col], x), mul(t, y)) for x, y in zip(a[i], a[r])]
            common = gcd(*(v for pair in row for v in pair)) or 1
            a[i] = [(x//common, y//common) for x, y in row]
        r += 1
    return r


def columns(orders, fit):
    return sorted([k for m in orders for k in (m, -m)] + ([0] if fit else []))


def matrix(orders, fit, offsets):
    keys = columns(orders, fit)
    samples = [[power(ETA, k*j) for k in keys] for j in range(6)]
    for t in offsets:
        p = power(NUM, t)
        samples.append([frequency(p, k, max(orders), 7**abs(t)) for k in keys])
    return samples


def verify_ranks():
    check(NUM == mul((2, 1), (2, 1)) and norm(NUM) == 49, "norm-7 generator")
    count = 0
    for fit in (False, True):
        for size in (1, 2, 3):
            worst = 0
            for orders in combinations(range(1, 13), size):
                keys = columns(orders, fit)
                visible = len({k % 6 for k in keys})
                need = len(keys)-visible
                rows = matrix(orders, fit, range(1, need+1))
                for i in sorted({0, need, max(0, need-1)}):
                    check(rank(rows[:6+i]) == visible+i, (fit, orders, i))
                worst = max(worst, need)
                count += 1
            print("Fitted" if fit else "Known", "level,", size, "distinct orders through 12, worst extras", worst)
    print("Exact matrices checked", count)
    for orders in ((2, 4), (3, 6), (3, 9), (6, 12)):
        print("Orders", orders, "grid ranks with [], [+1], [-1,+1], [+1,+2], [+1,+2,+3]",
              [rank(matrix(orders, False, ts)) for ts in ([], [1], [-1, 1], [1, 2], [1, 2, 3])])
    check(rank(matrix((3, 6), False, [-1, 1])) == 3, "opposite offsets")
    check(rank(matrix((3, 6), False, [1, 2])) == 4, "forward offsets")
    for d in (1, 2, 3, 4):
        shell = [mul((7**d, 0), power(ETA, j)) for j in range(6)]
        shell += [mul((7**(d-i), 0), power(NUM, i)) for i in range(1, d+1)]
        check(len(set(shell)) == len(shell) and {norm(p) for p in shell} == {7**(2*d)}, d)


def wave(id_, theta):
    if id_ == "flat":
        return 0.0
    one = sin(3*theta)
    if id_.startswith("two"):
        value = one*sin(theta-GOLD)
        other = (cos(2*theta+GOLD)-cos(4*theta-GOLD))/2
        check(abs(value-other) < 2e-14, (value, other))
        one = value
    return one if id_.endswith("+") else -one


def sign(x):
    return "0" if abs(x) < 1e-12 else "+" if x > 0 else "-"


def boards():
    source = HERE/"mixed.board.json"
    data = json.loads(source.read_text())
    print("Five profiles", sha256(source.read_bytes()).hexdigest())
    check(sorted(row["id"] for row in data["states"]) == ["flat", "one+", "one-", "two+", "two-"], "IDs")
    for row in data["states"]:
        name = row["id"]
        check(row["reading"] == "|".join(["10"]*6), name)
        check(all(abs(wave(name, j*pi/3)) < 1e-12 for j in range(6)), name)
        count = 0 if name == "flat" else 1 if name.startswith("one") else 2
        check(row["answers"] == {"profile": name, "constant": "yes" if count == 0 else "no",
                                 "wave-count": str(count)}, name)
        print(name, "deviations at 30 degrees, golden, twice golden",
              *(round(wave(name, theta), 9) for theta in (pi/6, GOLD, 2*GOLD)))
    yield data
    for angle in (GOLD, 2*GOLD):
        for row in data["states"]:
            row["reading"] += "|"+sign(wave(row["id"], angle))
        yield data


def replay(root):
    sizes = [(2, 3, 5), (2, 2, 3), (1, 1, 1)]
    if root:
        reader = root.resolve()
        print("Rust reader", sha256(reader.read_bytes()).hexdigest())
    with tempfile.TemporaryDirectory(dir=HERE, prefix="mixed-test-") as directory:
        path = Path(directory)/"reading.board.json"
        for i, data in enumerate(boards()):
            if root:
                path.write_text(json.dumps(data))
            for key, need in zip(data["questions"], sizes[i]):
                groups = {}
                for row in data["states"]:
                    groups.setdefault(row["reading"], set()).add(row["answers"][key])
                check(max(map(len, groups.values())) == need, key)
                if root:
                    result = json.loads(subprocess.check_output(
                        [reader, "--receipt", path, key]))
                    check((result["states"], result["reachable_readings"], result["labels_needed"],
                           result["fixed_width_bits"]) == (5, len(groups), need, (need-1).bit_length()), key)
                    labels = {e["state"]: e["label"] for e in result["receipts"]}
                    decoder = {e["reading"]: e["answers_in_label_order"] for e in result["decoder"]}
                    for row in data["states"]:
                        check(decoder[row["reading"]][labels[row["id"]]] == row["answers"][key], key)
                print(i, "extra signs", key, need, "labels", (need-1).bit_length(), "bits")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rust", type=Path, help="Rust reader executable")
    args = parser.parse_args()
    verify_ranks()
    replay(args.rust)
