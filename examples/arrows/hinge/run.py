import os, sys, time, subprocess as sp, tempfile
from pathlib import Path
from math import prod, isqrt


def run(name, k, primes, extra=()):
    assert __debug__ and len(set(primes)) == len(primes)
    for p in primes:
        assert p % 5 in [1, 4] and all(p % j for j in range(2, isqrt(p) + 1))
        now = time.time()
        sp.run(
            [
                "g++",
                "-std=c++17",
                "-O3",
                "-march=native",
                "-fopenmp",
                "-DPRIME=" + str(p),
                *extra,
                str(root / (name + ".cpp")),
                "-o",
                name,
            ],
            check=True,
        )
        with open("set" + str(k), "rb") as inp:
            res = sp.run(["./" + name], stdin=inp, capture_output=True, check=True)
        print(
            name,
            p,
            round(time.time() - now, 1),
            res.stderr.decode().strip(),
            res.stdout[:125],
            flush=True,
        )
        assert not res.stdout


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

root = Path(__file__).resolve().parent
dep = root.parent / "turn"


def main():
    import argparse

    if not __debug__:
        raise RuntimeError("Keep assertions enabled")
    cli = argparse.ArgumentParser()
    cli.add_argument("--part", choices=["cases", "other", "formal"], action="append")
    cli.add_argument("--jobs", type=int, default=4)
    parts = cli.parse_args()
    test = set(parts.part or ["cases", "other", "formal"])
    os.environ.update(
        OMP_NUM_THREADS=str(max(1, min(parts.jobs, 6))),
        PYTHONPATH=str(dep),
        PYTHONDONTWRITEBYTECODE="1",
        OPENBLAS_NUM_THREADS="1",
    )

    def py(s):
        sp.run([sys.executable, "-Bu", root / (s + ".py")], check=True)

    with tempfile.TemporaryDirectory(prefix="five-extras-") as tmp:
        cwd = os.getcwd()
        try:
            os.chdir(tmp)
            if "cases" in test:
                py("support")
                py("outside")
            if test & {"other", "formal"}:
                py("gen")
                py("gen2")
                lines = Path("set3").read_text().splitlines()
                assert (
                    len(lines) == 15100
                    and len(Path("set2").read_text().splitlines()) == 76
                )
                for line in lines:
                    n, d, *v = map(int, line.split())
                    assert len(v) == 40 and 1 <= d <= 5
                    C = [sum(map(abs, v[i::8])) for i in range(8)]
                    assert max(C[:6]) <= 45 and max(C[6:]) <= 20
            if "other" in test:
                sp.run(
                    [
                        "g++",
                        "-std=c++17",
                        "-O3",
                        "-march=native",
                        "-fopenmp",
                        "-fsanitize=signed-integer-overflow",
                        "-fno-sanitize-recover=all",
                        root / "relation.cpp",
                        "-o",
                        "relation",
                    ],
                    check=True,
                )
                with open("set3", "rb") as f, open("r3", "wb") as g:
                    sp.run(["./relation"], stdin=f, stdout=g, check=True)
                py("final_rows")
            if "formal" in test:
                assert len(set(PRIMES[:14])) == 14 and prod(PRIMES[:14]) > 20000**12
                run("formal", 3, PRIMES[:14])
        finally:
            os.chdir(cwd)
    print("Passed", sorted(test))


if __name__ == "__main__":
    main()
