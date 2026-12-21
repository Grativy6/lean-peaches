"""Regenerate the 32-case exclusion in a temporary directory."""

from pathlib import Path
import argparse, os, subprocess as sp, sys, tempfile
import basis

here = Path(__file__).resolve().parent


def read(rows, first, last):
    data = []
    for s in rows:
        if not s.strip():
            continue
        entry = s.split()
        assert len(entry) == 9
        i, nodesets, n, d, x, y, z, open_cells = map(int, entry[:8])
        assert 1 <= i <= 32 and 0 < nodesets <= 32 and 12 <= d <= 56
        assert min(x, y, z, open_cells) >= 0 and open_cells == 0
        assert n == 2 * (x + y + z + open_cells) - 4096
        data.append(tuple(map(int, entry[:8])))
    assert [m[0] for m in data] == list(range(first, last + 1))
    return data


def total(data):
    print(
        "cases",
        len(data),
        "boxes",
        sum(v[2] for v in data),
        "max depth",
        max(v[3] for v in data),
        "order",
        sum(v[4] for v in data),
        "T",
        sum(v[5] for v in data),
        "O",
        sum(v[6] for v in data),
        "unresolved",
        sum(v[7] for v in data),
        flush=True,
    )


def run(phase, cwd, args):
    print("Testing", phase, flush=True)
    flags = ["-std=c++20", "-march=native", "-fopenmp", "-fno-math-errno", "-O3"]
    if args.sanitize or phase == "controls":
        flags += ["-fsanitize=undefined", "-fno-sanitize-recover=all"]
    exe = cwd / phase
    sp.run(
        [os.environ.get("CXX", "g++"), *flags, here / (phase + ".cpp"), "-o", exe],
        check=True,
        cwd=cwd,
    )
    if phase == "controls":
        sp.run([exe], cwd=cwd, check=True)
        return
    with sp.Popen(
        [exe, str(args.first), str(args.last)], stdout=sp.PIPE, text=True, cwd=cwd
    ) as p:
        log = []
        for s in p.stdout:
            print(s, end="", flush=True)
            log.append(s)
        code = p.wait()
        if code:
            raise SystemExit("Search failed or returned unresolved boxes")
    data = read(log, args.first, args.last)
    total(data)
    reference = read((here / (phase + ".log")).read_text().splitlines(), 1, 32)
    if data != reference[args.first - 1 : args.last]:
        raise RuntimeError(
            "No open boxes, but branch counts changed. Inspect the new run."
        )
    print("All proof counts agree. Elapsed times may vary.", flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Keep assertions enabled")
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument(
        "--part", action="append", choices=["controls", "ranges", "direct"]
    )
    cli.add_argument("--jobs", default=4, type=int)
    cli.add_argument("--first", default=1, type=int)
    cli.add_argument("--last", default=32, type=int)
    cli.add_argument("--sanitize", action="store_true")
    cli.add_argument(
        "--receipts", action="store_true", help="Summarize saved counts only"
    )
    opts = cli.parse_args()
    if not (1 <= opts.first <= opts.last <= 32 and opts.jobs >= 1):
        cli.error("Invalid rows or job count")
    os.environ["OMP_NUM_THREADS"] = str(opts.jobs)
    with tempfile.TemporaryDirectory(prefix="twelve-arrows-") as tmp:
        cwd = Path(tmp)
        basis.write(cwd / "diagrams")
        assert (cwd / "diagrams").read_bytes() == (here / "diagrams").read_bytes()
        if opts.receipts:
            for label in ["ranges", "direct"]:
                print(label, "recorded results")
                total(read((here / (label + ".log")).read_text().splitlines(), 1, 32))
        else:
            for name in opts.part or ["controls", "ranges", "direct"]:
                run(name, cwd, opts)
