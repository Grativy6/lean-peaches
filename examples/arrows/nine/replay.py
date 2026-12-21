"""Exhaust the four remaining coefficient families and the shifted centers.
Run from anywhere, with numpy and GNU C++17 and assertions enabled.
"""

import argparse, os, sys, tempfile, subprocess, math, time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import numpy as np

root = Path(__file__).resolve().parent
code = root / "check"
shared = root / "shared"
if not shared.is_dir():
    shared = root.parent / "edge" / "exclusions"
sys.path[:0] = [str(code), str(shared)]
import options as o
import folded, sixdata

PRIMES = [
    10009,
    10039,
    10061,
    10069,
    10079,
    10091,
    10099,
    10111,
    10139,
    10141,
    10151,
    10159,
    10169,
    10181,
    10211,
    10259,
    10271,
    10289,
    10301,
    10321,
    10331,
    10369,
    10391,
    10399,
]


def verify_primes():
    for p in PRIMES + [80021, 1009]:
        assert p % 5 in (1, 4)
        assert all(p % j for j in range(2, math.isqrt(p) + 1))
    assert len(set(PRIMES)) == 24 and math.prod(PRIMES) > 10**96
    assert all(10000 < p < 11000 for p in PRIMES)


def run_steps(parts, cpu):
    start = time.monotonic()

    def mark(*args):
        print(round(time.monotonic() - start, 1), *args, flush=True)

    def call(cmd, stdin=None, output=None, jobs=1):
        with open(stdin or os.devnull, "rb") as i:
            p = subprocess.run(
                cmd,
                stdin=i,
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                env=dict(
                    os.environ,
                    OMP_NUM_THREADS=str(jobs),
                    PYTHONPATH=os.pathsep.join(map(str, [shared, code])),
                    OPENBLAS_NUM_THREADS="1",
                    PYTHONDONTWRITEBYTECODE="1",
                ),
            )
        if p.returncode:
            print(cmd, p.stdout[-600:], p.stderr[-1500:])
            p.check_returncode()
        if output:
            Path(output).write_bytes(p.stdout)
        elif p.stdout:
            mark(p.stdout.decode().strip())
        return p.stdout, p.stderr.decode().strip()

    def py(module, *args):
        return call([sys.executable, "-B", "-u", str(code / (module + ".py")), *args])

    def build(name, check=False):
        extra = (
            ["-fsanitize=signed-integer-overflow", "-fno-sanitize-recover=all"]
            if check
            else []
        )
        call(
            [
                os.environ.get("CXX", "g++"),
                "-std=c++17",
                "-O3",
                "-march=native",
                "-fopenmp",
                *extra,
                str(code / (name + ".cpp")),
                "-o",
                name,
            ]
        )

    def count(name, n):
        with open(name, "rb") as f:
            actual = sum(1 for _ in f)
        assert actual == n, (name, actual, n)
        mark(name, actual)

    def allp(exe, src=None, *args):
        def one(p):
            out, log = call(["./" + exe, str(p), *args], src, "out-" + str(p))
            assert not out, (p, out[:200])
            assert len(log.splitlines()) == 8 and any(
                int(y) > 0 for k in log.splitlines() for y in k.split()[1:]
            )
            return log

        with ThreadPoolExecutor(max_workers=cpu) as pool:
            for i, stats in enumerate(pool.map(one, PRIMES)):
                if i == 0:
                    print(stats, flush=True)
                if i % 4 == 3:
                    mark(exe, *args, i + 1, "primes, no survivor")

    verify_primes()
    if parts & {"line", "two"}:
        with open("s6", "w") as f:
            sixdata.make(f)
        count("s6", 546)
        assert abs(np.loadtxt("s6", dtype=int)[:, 1:]).max() <= 4
    if parts & {"line", "reduced"}:
        build("twovectors")
    if "line" in parts:
        build("line", True)
        _, s = call(["./line"], "s6", "k1")
        mark(s)
        count("k1", 17117)
        py("line")
        count("live1", 3370)
        ar = np.loadtxt("live1", dtype=int)
        assert (
            abs(ar[:, 2:].reshape(-1, 9, 8)).sum(1).max() <= 80 and ar[:, 1].max() <= 10
        )
        allp("twovectors", "live1", "0")
    if "fold" in parts:
        folded.save4(Path("splits"))
        build("relation", True)
        build("folded")
        _, s = call(["./relation"], "splits", "hs")
        mark(s)
        assert Path("hs").stat().st_size
        allp("folded", "hs")
    if "reduced" in parts:
        py("reduced")
        count("n8", 2018)
        A = np.loadtxt("n8", dtype=int)
        assert A[:, 1].max() < 16 and abs(A[:, 2:]).max() <= 8
        allp("twovectors", "n8", "1")
    if "omission" in parts:
        py("sparse6")
        count("sp6-8", 5135)
        A = np.loadtxt("sp6-8", dtype=int)
        assert A[:, 1].max() <= 6 and abs(A[:, 3:].reshape(-1, 8, 8)).sum(1).max() <= 24
        build("omission")
        allp("omission")
    if "two" in parts:
        py("flags")
        build("two", True)
        _, info = call(["./two"], "s6", "keys", cpu)
        mark("two", info)
        count("keys", 9347)
        py("plane_test", "keys")
    if "seven" in parts:
        py("sparse7")
        build("projection", True)
        _, info = call(["./projection"], "sparse7.in", "hits7", cpu)
        mark("projection", info)
        count("hits7", 22)
        for v in np.loadtxt("hits7", dtype=int):
            assert int(v[1]).bit_count() == 1
    if "stars" in parts:
        py("flags")
        py("centers", "fiber9")
        py("symmetry")
        count("symfull", 1261)
        build("stars", True)
        _, info = call(["./stars"], "symfull", "traceall", cpu)
        mark("stars", info)
        count("traceall", 14)
        py("last")
    mark("Completed", sorted(parts))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Keep assertions enabled")
    allparts = {"line", "two", "fold", "reduced", "omission", "seven", "stars"}
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--part", action="append", choices=sorted(allparts))
    cli.add_argument("--jobs", type=int, default=4)
    args = cli.parse_args()
    with tempfile.TemporaryDirectory(prefix="nine-arrows-") as tmp:
        original = Path.cwd()
        try:
            os.chdir(tmp)
            run_steps(set(args.part or allparts), max(1, min(8, args.jobs)))
        finally:
            os.chdir(original)
