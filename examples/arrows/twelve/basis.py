"""Translate the 32 earlier rows into the exact chart inputs."""

from pathlib import Path
import os, sys, csv
from itertools import product
from fractions import Fraction

here = Path(__file__).resolve().parent
earlier = here.parent / "hinge"
sys.path.append(str(here.parent / "turn"))
from frames import (
    I,
    H,
    F,
    O,
    add,
    mul,
    sub,
    sc,
    sq,
    dot,
    neg,
    canon,
    gaps,
    times,
    divide,
    adj,
    det,
    lin,
    groups,
)


def base():
    with open(earlier / "remaining.csv", newline="", encoding="utf8") as f:
        for n, line in enumerate(csv.reader(f)):
            if n == 0:
                continue
            i, j, k, l, a, b = map(int, line[:6])
            h = next(x for x in H if sq(x) == (a, b))
            assert i + j + k + l == 5
            yield n, (i, j, k, l, a, b), h


def check_constants():
    # pi/4 = 4 atan(1/5) - atan(1/239). Alternating series brackets.
    def atan(d, n):
        return sum(
            Fraction((-1) ** k, d ** (2 * k + 1) * (2 * k + 1)) for k in range(n)
        )

    assert 16 * atan(5, 9) - 4 * atan(239, 4) < Fraction(355, 113)
    coeff = adj(F)
    d = det(F)
    G = list(groups())
    for size in set(map(sq, H)):
        orbit = {h for h in H if sq(h) == size}
        assert {divide(lin(lin(min(orbit), coeff), g), d) for g in G} == orbit
    assert len(H) == 64 and abs(det(F)) == 8


def generate():
    check_constants()
    assert len(list(base())) == 32
    for num, t, h in base():
        i, j, k, l, aa, bb = t
        normals = {canon(x) for x in gaps(I) if sq(x) == (8, -4) and dot(x, h) == O}
        n = len(normals)
        assert n in (3, 5)
        for v in normals:
            assert {
                sub(x, divide(times(mul(dot(x, v), (1, 1)), v), 2)) for x in H
            } == set(H)
        goal = {3: (4, -2), 5: (-2, 2)}[n]
        assert all(
            sum(1 for w in normals if canon(dot(v, w)) == canon(goal)) == 2
            for v in normals
        )
        yield num, (i, j, k, l, n), h, min(normals)


def write(dest):
    with open(dest, "x") as out:
        for num, t, h, e in generate():
            print(num, *t, *h, *e, file=out)
        for x in H:
            print(*x, file=out)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Leave assertions enabled")
    import tempfile

    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "diagrams"
        write(path)
        assert path.read_bytes() == (here / "diagrams").read_bytes()
        print(
            "All 32 rows, stabilizers, initial directions and symmetry sectors verified."
        )
