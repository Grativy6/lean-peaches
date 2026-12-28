"""Two readers for one handoff question. Python 3.11+, Rust 2021, no network."""
import argparse
from collections import Counter
from functools import lru_cache
import hashlib
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]


def require(ok, item):
    if not ok:
        raise ValueError(item)


@lru_cache(None)
def contents(name):
    p = (REPO / name).resolve()
    require((REPO / "examples") in p.parents and ".." not in Path(name).parts, name)
    return p.read_text(encoding="utf-8")


def read_one(fields):
    kit, full, rule, term, lean, li, rocq, ri, common, ti = fields
    module, name = full.split(".")
    start = int(ti) - 1
    terms = contents(common).splitlines()
    require(start >= 0 and terms[start].split(" : ")[0] == "@@ " + term, (kit, term))
    body = "\n".join(terms[start + 1:]).split("\n@@ ", 1)[0].rstrip("\n")
    require(body and (rule == "body" or (rule == "name" and body == full)), full)
    for file, num, ext, kind, word in [
        (lean, li, ".lean", "theorem", "def"),
        (rocq, ri, ".v", "(?:Theorem|Lemma)", "Definition"),
    ]:
        require(Path(file).name == module + ext and int(num) > 0, file)
        text = contents(file)
        line = text.splitlines()[int(num)-1]
        require(re.match(kind + " " + re.escape(name) + r"\b", line), (full, file))
        if rule == "body":
            marker = word + " " + term + " : Prop :=\n"
            require(text.splitlines().count(marker.rstrip()) == 1, file)
            expected = marker + body + ("\n.\n" if ext == ".v" else "\n")
            require(expected in text, (full, "expression"))
            ending = "." if ext == ".v" else " :="
            require(line.startswith(("Theorem" if ext == ".v" else "theorem") +
                                    " " + name + " : " + term + ending), (full, "law"))
    return name, full


def price(rows):
    names = [read_one(row) for row in rows]
    counts = Counter(name for name, _ in names)
    require(len(set(full for _, full in names)) == len(names) > 0, "repeated address")
    return "".join(f"{full}\t{counts[name]}\t{(counts[name]-1).bit_length()}\n"
                   for name, full in sorted(names)).encode("utf-8")


def run(write=False):
    raw = (HERE / "laws.tsv").read_text(encoding="utf-8")
    rows = [line.split("\t") for line in raw.splitlines()]
    kits = json.loads((HERE / "kits.json").read_bytes())
    require(set(kits) == {x[0] for x in rows}, "unmapped kit")
    for k, _, _, _, left, _, right, _, common, _ in rows:
        meta = kits[k]
        require(meta["terms"] == common and all(v.startswith(meta["folder"] + "/")
                for v in (left, right)), k)
    expected = price(rows)
    bucket = Counter(x[1].split(".")[1] for x in rows)
    top = bucket.most_common(1)[0]
    print(len(rows), "pairs,", len(bucket), "distinct short names,", sum(v>1 for v in bucket.values()), "ambiguous")
    print("Largest group", *top, "bits", (top[1]-1).bit_length())
    def encode(batch):
        return "".join("\t".join(x)+"\n" for x in batch).encode("utf-8")
    crossed = [x.copy() for x in rows if x[1].endswith(".price_law")][:2]
    crossed[0][6:8] = crossed[1][6:8]
    moved = rows[0].copy()
    moved[5] = str(int(moved[5])+1)
    swapped = rows[0].copy()
    swapped[9] = rows[1][9]
    controls = [crossed, [moved], [swapped], [rows[0], rows[0]]]
    for change in controls:
        try:
            price(change)
        except ValueError:
            continue
        raise ValueError("Python accepted a changed input")
    with TemporaryDirectory() as tmp:
        exe = Path(tmp) / "check"
        for opt in ["0", "3"]:
            subprocess.run(["rustc", "--edition=2021", "-Dwarnings", "-C", "opt-level="+opt,
                            "-C", "overflow-checks=yes", str(HERE / "reader.rs"), "-o", str(exe)], check=True)
            def rust(batch):
                return subprocess.run([exe], cwd=REPO, input=encode(batch), capture_output=True, timeout=90)
            for batch in (rows, reversed(rows)):
                reply = rust(batch)
                require(reply.returncode == 0 and reply.stdout == expected, (opt, reply.stderr[:400]))
            for bad in controls:
                result = rust(bad)
                require(result.returncode != 0 and not result.stdout, "Rust accepted a changed input")
            print("PASS Rust", opt, "forward and reverse, crossed names, moved line, changed term and duplicate")
    assert_path = HERE / "answers.tsv"
    if write:
        with assert_path.open("xb") as f:
            f.write(expected)
    require(assert_path.read_bytes() == expected, "changed answer table")
    print("PASS Python and Rust", hashlib.sha256(expected).hexdigest())


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--save-new", action="store_true", help="Save a new answer file only if absent.")
    run(cli.parse_args().save_new)
