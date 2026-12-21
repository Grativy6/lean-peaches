"""A restricted ten-arrow construction attempt, separate from the lower bound."""

from pathlib import Path
import tempfile, subprocess, os, itertools, math
import numpy as np
from concurrent.futures import ThreadPoolExecutor
from replay import verify_primes, PRIMES
from columns import dot


def checks():
    # Choose the six lines of one icosahedron. Check their signed Gram symmetries.
    rows = []
    eye = np.eye(3, dtype=int)
    for i in range(3):
        for s in (-1, 1):
            y = s * eye[(i + 2) % 3]
            rows.append(np.r_[eye[(i + 1) % 3] - y, y])
    a = np.array(rows)
    assert np.linalg.matrix_rank(a) == 6
    signs = list(itertools.product([1, -1], repeat=6))
    vals = np.array(signs) @ a
    assert len(set(map(tuple, vals))) == 64 and not np.any(vals % 2)

    def mag(row):
        return tuple(map(int, dot(row, row)))

    cases = {}
    for sig, x in zip(signs, vals):
        cases.setdefault(mag(x // 2), set()).add(sig)
    assert len(cases) == 4 and (3, -1) not in cases
    # Singleton and singleton-vs-empty sizes of the shared adjustment.
    assert all((4 * a, 4 * b) != (3, -1) for a, b in cases)
    assert all(
        (a + b * phi) % p not in (0, (3 - phi) % p)
        and (4 * (a + b * phi) + phi - 3) % p != 0
        for p in PRIMES
        for phi in [next(j for j in range(p) if (j * j - j - 1) % p == 0)]
        for a, b in cases
    )
    gram = np.array([[dot(x, y) for y in rows] for x in rows])
    seen = {name: set() for name in cases}
    for p in itertools.permutations(range(6)):
        chi = [1] + [
            1 if (gram[0, i] == gram[p[0], p[i]]).all() else -1 for i in range(1, 6)
        ]
        if not all(
            (gram[i, j] == chi[i] * chi[j] * gram[p[i], p[j]]).all()
            for i in range(6)
            for j in range(6)
        ):
            continue
        for name, labels in cases.items():
            x = min(labels)
            for factor in (1, -1):
                seen[name].add(tuple(factor * chi[i] * x[p[i]] for i in range(6)))
    assert seen == cases
    # H and -H shifts in the added subset-sum space supply both tips
    # of every I axis by a single sign flip from the base point.
    want = {tuple(s * 2 * r) for s in (1, -1) for r in rows}
    for h in vals:
        actual = {tuple(v + s * h) for s in (1, -1) for v in vals}
        assert want <= actual
    # D and C have canonical orientations inside the base signed cloud.
    from columns import half

    base = set(map(tuple, vals))

    def reflect(x):
        return np.asarray(x)[[0, 2, 1, 3, 5, 4]]

    assert any(
        all(tuple(2 * f(x)) in base for x in half) for f in (np.asarray, reflect)
    )
    assert all(
        tuple(np.r_[-2 * np.array(s), 2 * np.array(s)]) in base
        for s in itertools.product([-1, 1], repeat=3)
    )
    print("Six fixed directions. Four height orbits", sorted(map(len, cases.values())))


def main():
    if not __debug__:
        raise RuntimeError("Keep assertions enabled")
    verify_primes()
    checks()
    src = Path(__file__).resolve().parent / "check" / "try_ten.cpp"
    with tempfile.TemporaryDirectory(prefix="try-ten-") as d:
        dest = Path(d) / "ten"
        subprocess.run(
            [
                os.environ.get("CXX", "g++"),
                "-O3",
                "-march=native",
                "-std=c++17",
                str(src),
                "-o",
                dest,
            ],
            check=True,
        )

        def run(p):
            r = subprocess.run(
                [dest, str(p)],
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                check=True,
            )
            if r.stdout:
                raise ArithmeticError(str((p, r.stdout[:130])))
            lines = r.stderr.decode().splitlines()
            assert len(lines) == 18 and int(lines[-1].split()[3]) == 0
            return p, lines[-2:]

        with ThreadPoolExecutor(max_workers=4) as pool:
            for p, counts in pool.map(run, PRIMES):
                print(p, *counts, flush=True)
    print("No completion through these two prescribed opposite shifts.")


if __name__ == "__main__":
    main()
