"""Run with Python 3.10+ on PATH alongside the pinned Lean tools. No network."""
import argparse
import hashlib
from itertools import product
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
PARTS = ["Paths", "Scopes", "Omission", "Minimum", "Orchard", "Receipt"]


def run(root, *cmd, output=None):
    p = subprocess.run(cmd, cwd=root, env=dict(os.environ, LEAN_PATH=str(root)),
                       stdout=output or subprocess.PIPE, stderr=subprocess.PIPE, check=False)
    s = (p.stdout or b"").decode("utf-8")
    if p.returncode or p.stderr or "sorryAx" in s:
        raise RuntimeError(f"{cmd[0]} failed\n{s[-1200:]}\n{p.stderr.decode()[-1000:]}")
    return s


def audit(root, dual):
    version = run(root, "lean", "--version").strip()
    print(version, flush=True)
    if (HERE / "lean-toolchain").read_text().split(":v")[-1].strip() not in version:
        raise RuntimeError("Use the supplied lean-toolchain.")
    names = []
    for stem in PARTS:
        src = HERE / (stem + ".lean")
        code = src.read_text(encoding="utf-8")
        ns = re.search(r"^namespace (\S+)", code, re.M)[1]
        if re.search(r"\b(sorry|admit|native_decide|axiom)\b", code):
            raise RuntimeError("Unexpected proof token")
        local = [ns + "." + n for n in re.findall(r"^theorem (\w+)", code, re.M)]
        names.extend(local)
        shutil.copyfile(src, root / src.name)
        run(root, "lean", "-j1", "-DwarningAsError=true", "-o", stem+".olean", src.name)
        print(f"{src.name}  {len(local)} public theorems", flush=True)
    src = "import Receipt\n" + "".join("#print axioms "+n+"\n" for n in names)
    (root / "Audit.lean").write_text(src, encoding="utf-8")
    out = run(root, "lean", "-o", "Audit.olean", "Audit.lean")
    recorded = {}
    for line in out.splitlines():
        m = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^]]+)\])", line)
        if not m:
            raise RuntimeError(line)
        n, used = m.groups()
        deps = set(used.split(", ")) if used else set()
        if deps - {"propext", "Classical.choice", "Quot.sound"}:
            raise RuntimeError(line)
        recorded[n] = deps
    if set(recorded) != set(names) or len(recorded) != len(names):
        raise RuntimeError("Audit manifest mismatch")
    print(f"Checked {len(names)} public theorems. {sum(not v for v in recorded.values())} use no axioms.")
    print("Standard axiom dependencies", sorted(set().union(*recorded.values())))
    if dual:
        target = root / "proof.ndjson"
        with target.open("wb") as f:
            run(root, "leanexport", "Audit", "--", *names, output=f)
        digest = hashlib.sha256(target.read_bytes()).hexdigest()
        print("Shared Lean export SHA-256", digest, flush=True)
        first = run(root, "leanchecker", "--from-export", str(target))
        if "Lean default kernel accepts" not in first:
            raise RuntimeError("Unexpected kernel output")
        print(first.strip(), flush=True)
        second = run(root, "lean4lean", "-v", "--import", str(target))
        added = {x.split("adding thmDecl ", 1)[1].split()[0]
                 for x in second.splitlines() if "adding thmDecl " in x}
        if set(names) - added or digest != hashlib.sha256(target.read_bytes()).hexdigest():
            raise RuntimeError("Second reader mismatch")
        print(f"lean4lean checked the same export including all {len(names)} public theorems.")
    print(out, end="")


def census():
    def blocked(x):
        a,b,c,d = x
        return (a and b) or (c and d)
    rows = list(product([0,1], repeat=4))
    counts = [0,0,0]
    for row in rows[:8]:
        inv = tuple(1-x for x in row)
        counts[blocked(row) + blocked(inv)] += 1
    if counts != [2,5,1]:
        raise RuntimeError("Pair census")
    print("Eight complementary pairs: 2 clear, 5 mixed, 1 blocked.")
    all_scopes = [0,0,0]
    for mask in range(1,1 << 16):
        answers = {blocked(r) for i,r in enumerate(rows) if mask >> i & 1}
        all_scopes[sum(answers) + (0 not in answers)] += 1
    if all_scopes != [511,64897,127]:
        raise RuntimeError("Scope census")
    print("65,535 nonempty scopes: 511 clear, 64,897 mixed, 127 blocked.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--dual", action="store_true", help="also check one export with both proof readers")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as temp:
        audit(Path(temp), args.dual)
    census()
