"""Run the shared-octahedron-face check."""

import os, subprocess, sys, tempfile
from pathlib import Path

root = Path(__file__).resolve().parent
if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Keep assertions enabled")
    os.environ.update(
        PYTHONPATH=str(root.parent / "turn"),
        OMP_NUM_THREADS="4",
    )
    with tempfile.TemporaryDirectory(prefix="eleven-face-") as tmp:

        def run(args, **kw):
            res = subprocess.run(args, cwd=tmp, **kw)
            if res.returncode and res.stderr:
                print(res.stderr.decode()[-1000:])
            res.check_returncode()
            return res

        def py(name):
            run([sys.executable, "-Bu", root / (name + ".py")])

        py("faces")
        for exe, infile in [("rank4", "fullaxes"), ("arc", "caxes")]:
            run(
                [
                    "g++",
                    "-O3",
                    "-fopenmp",
                    "-std=c++17",
                    "-march=native",
                    "-fsanitize=undefined",
                    "-fno-sanitize-recover=all",
                    root / (exe + ".cpp"),
                    "-o",
                    exe,
                ]
            )
            with open(Path(tmp) / infile, "rb") as inp:
                r = run(["./" + exe], stdin=inp, capture_output=True)
            print(
                exe,
                r.stderr.decode().strip(),
                len(r.stdout.splitlines()),
                "rows remaining",
            )
            if exe == "rank4":
                (Path(tmp) / "missing").write_bytes(r.stdout)
                py("rank_one")
                py("edges")
                with open(Path(tmp) / "edges", "rb") as inp:
                    pairs = run(["./rank4", "edges"], stdin=inp, capture_output=True)
                assert not pairs.stdout
                print("No two disjoint nonparallel edges in 8192 frames.")
                py("tetra")
                with open(Path(tmp) / "tetra", "rb") as inp:
                    pairs = run(["./rank4", "tetra"], stdin=inp, capture_output=True)
                assert not pairs.stdout
                print(
                    "No tetrahedron in two masks in 98304 frames.",
                    pairs.stderr.decode().strip(),
                )
                py("square")
                with open(Path(tmp) / "square", "rb") as inp:
                    s = run(["./rank4", "square"], stdin=inp, capture_output=True)
                assert not s.stdout
                print("Opposite pair plus a third corner, no survivors in 8192 frames.")
            else:
                assert not r.stdout, r.stdout[:50]
        print("No octahedron face with a shared mask.")
