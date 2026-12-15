"""Finite controls for the Room B scouting note. No external packages.

python3 -B scout.py
python3 -B scout.py --rust /path/to/clean-peaches-reader
"""
import argparse
import copy
from hashlib import sha256
import itertools
import json
from math import acos, cos, degrees, isqrt, pi, remainder, sin, sqrt
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
GOLD = pi*(3-sqrt(5))
LATTICE = acos(11/14)


def require(ok, context):
    if not ok:
        raise ValueError(context)


def orbit(pair):
    a, b = pair
    out = set()
    for _ in range(6):
        out.add((a, b))
        a, b = -b, a+b
    return out


def shells():
    # 4Q = (2a+b)^2 + 3b^2, and also with a,b interchanged.
    expected = {3: [(1, 1)], 7: [(2, 1), (3, -1)], 17: [],
                21: [(1, 4), (4, 1)], 28: [(4, 2), (6, -2)],
                49: [(7, 0), (3, 5), (8, -5)]}
    for n, seeds in expected.items():
        lim = isqrt(4*n//3)
        actual = {(a, b) for a, b in itertools.product(range(-lim, lim+1), repeat=2)
                  if a*a+a*b+b*b == n}
        require(actual == set().union(*(orbit(s) for s in seeds)), (n, actual))
        print("norm", n, "points", len(actual), "orbits", len(seeds))
    # Real part of (3+5 eta)^m computed by direct integer multiplication.
    a, b, prev, cur = 3, 5, 2, 11
    for m in range(1, 257):
        require(cur == 2*a+b and cur % 7 != 0, m)
        if m == 3:
            require(cur == -286, cur)
        a, b = 3*a-5*b, 5*a+8*b
        prev, cur = cur, 11*cur-49*prev
    print("Exact recurrence and nonalignment checked through m=256.")


def signed_values(angles, m, phase):
    return [sin(m*angle+phase) for angle in angles]


def margin(offset, cap):
    return min((sin(abs(remainder(m*offset, pi))/2), m) for m in range(3, cap+1, 3))


def controls():
    for n in (5, 6):
        angles = [2*pi*j/n for j in range(n)]
        values = signed_values(angles, 3, 0)
        print(n, "equally spaced probes", [round(v, 6) if abs(v)>1e-12 else 0 for v in values])
    require(abs(72*GOLD/pi-55-((1+sqrt(5))/2)**-12) < 1e-13, "Fibonacci residual")
    require(abs(cos(3*LATTICE)+143/343) < 1e-13, "order 3 cosine")
    print("Golden and lattice samples at phase zero", sin(3*GOLD), sin(3*LATTICE))
    # Independent direct evaluation on a phase grid. Each sine and hence
    # the maximum absolute reading is 1-Lipschitz in phase.
    count = 2048
    for cap in (3, 6, 12, 72):
        k = cap//3
        chosen = pi/(3*(k+1))
        best = sin(pi/(2*(k+1)))
        require(abs(margin(chosen, cap)[0]-best) < 1e-13, cap)
        for j in range(901):
            require(margin(j*pi/2700, cap)[0] <= best+1e-12, (cap, j))
        print("cap", cap, "chosen angle", round(degrees(chosen), 6), "degrees")
        for name, angle in (("chosen", chosen), ("golden", GOLD), ("norm-7", LATTICE)):
            mu, order = margin(angle, cap)
            points = [j*pi/3 for j in range(6)]+[angle]
            approx = min(max(abs(v) for v in signed_values(points, m, i*pi/count))
                         for m in range(1, cap+1) for i in range(count))
            require(mu-1e-12 <= approx <= mu+pi/(2*count)+1e-12, (name, cap, mu, approx))
            print(" ", name, "worst margin %.9f" % mu, "one minimizing order", order)
    print("901 extra angles per cap and 2048 phases per order cross-checked.")


def rust(root):
    reader = root.resolve()
    board = json.loads((HERE/"ring.board.json").read_text())
    print("Rust reader", sha256(reader.read_bytes()).hexdigest())
    refined = copy.deepcopy(board)
    require([s["id"] for s in board["states"]] == ["flat", "raised", "lowered"], "roster")
    for row, coeff in zip(refined["states"], (0, 1, -1)):
        require(row["reading"] == "|".join(["10"]*6), row)
        expected = ["yes", "yes" if coeff == 0 else "no", str(10+coeff)]
        require([row["answers"][key] for key in board["questions"]] == expected, row)
        delta = coeff*sin(3*GOLD)
        row["reading"] += "|" + ("+" if delta > 0 else "-" if delta < 0 else "0")
    with tempfile.TemporaryDirectory(dir=HERE, prefix="test-") as temp:
        path = Path(temp)/"test.board.json"
        for name, rows, sizes in (("six", board, (1, 2, 3)), ("plus sign at golden angle", refined, (1, 1, 1))):
            path.write_text(json.dumps(rows))
            for key, size in zip(rows["questions"], sizes):
                result = json.loads(subprocess.check_output(
                    [reader, "--receipt", path, key]))
                require(result["states"] == 3 and result["labels_needed"] == size and
                        result["fixed_width_bits"] == (size-1).bit_length(), result)
                labels = {rec["state"]: rec["label"] for rec in result["receipts"]}
                decode = {r["reading"]: r["answers_in_label_order"] for r in result["decoder"]}
                for row in rows["states"]:
                    msg = labels[row["id"]]
                    require(decode[row["reading"]][msg] == row["answers"][key], row)
                print(name, key, size, "labels", result["fixed_width_bits"], "bits")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rust", type=Path, help="Rust reader executable")
    args = parser.parse_args()
    shells()
    controls()
    if args.rust:
        rust(args.rust)
