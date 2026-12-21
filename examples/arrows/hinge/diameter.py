"""A pair of opposite octahedron corners made by one extra mask."""

import sys, math
from pathlib import Path

sys.path.append(
    str(Path(__file__).resolve().parent.parent / "turn")
)
from gen2 import *


def generate():
    f = adj(F)
    d = det(F)
    with open("set3", "w") as g:
        for i, w in enumerate([(-1, 0, 0, 1, 0, 0), (1, 0, 0, 0, 0, 0)]):
            group = [p for p in groups() if lin(lin(w, f), p) == sc(d, w)]
            seen = set()
            q = []
            for h in H:
                if h in seen:
                    continue
                seen.update(
                    sc(t, divide(lin(lin(h, f), p), d)) for p in group for t in [1, -1]
                )
                assert any(cross(h, w))
                q.append([sc(D, x) for x in (h, neg(h), w)])
            print(i, len(q))
            with open(f"poss{100+i}.json", "w") as out:
                json.dump(q, out)
            data(100 + i, {3: g})


if __name__ == "__main__":
    import tempfile, sys, subprocess, os
    from pathlib import Path
    import run, final_rows
    from replay import signs

    root = Path(__file__).resolve().parent
    if not __debug__:
        raise RuntimeError("Keep assertions enabled")
    with tempfile.TemporaryDirectory(prefix="eleven-diameter-") as where:
        cwd = os.getcwd()
        try:
            os.chdir(where)
            generate()
            rows = Path("set3").read_text().splitlines()
            assert len(rows) == 2912
            for row in rows:
                o, d, *v = map(int, row.split())
                assert 1 <= d <= 5
                C = [sum(map(abs, v[i::8])) for i in range(8)]
                assert max(C[:6]) <= 45 and max(C[6:]) <= 20
            os.environ["OMP_NUM_THREADS"] = "5"
            subprocess.run(
                [
                    "g++",
                    "-std=c++17",
                    "-O3",
                    "-fsanitize=signed-integer-overflow",
                    "-fno-sanitize-recover=all",
                    "-DDIAMETER",
                    "-fopenmp",
                    "-march=native",
                    root / "relation.cpp",
                    "-o",
                    "rel",
                ],
                check=True,
            )
            with open("set3", "rb") as inp, open("r3", "wb") as out:
                subprocess.run(["./rel"], stdin=inp, stdout=out, check=True)
            latest = list(final_rows.read())
            seen = {(d, V) for *_, d, V in latest}
            print("Further relations", len(latest), "distinct ordered sets", len(seen))
            assert (len(latest), len(seen)) == (1112, 352)
            for d, V in seen:
                if d == 1:
                    continue
                assert sorted(v[6] for v in V) == [-d, 0, 0, 0, d]
                assert not any(
                    x[-1] == 0 and sc(2, sq(x[:6])) == sc(d * d, (6, -3))
                    for x in signs(V, d)
                )
            print("Unit denominators or missing zero-height radius.")
            assert math.prod(run.PRIMES[:14]) > 20000**12
            run.run("formal", 3, run.PRIMES[:14], ["-DDIAMETER"])
            print("No completion with a shared diameter.")
        finally:
            os.chdir(cwd)
