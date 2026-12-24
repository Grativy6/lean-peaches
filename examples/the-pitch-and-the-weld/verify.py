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
PARTS = ["Bench", "Fixed", "Live", "Hearing", "Hall", "Verdict", "Encore", "Joint"]


def run(root, *cmd, output=None):
    p = subprocess.run(cmd, cwd=root, env=dict(os.environ, LEAN_PATH=str(root)),
                       stdout=output or subprocess.PIPE, stderr=subprocess.PIPE, check=False)
    s = (p.stdout or b"").decode("utf-8")
    if p.returncode or p.stderr or "sorryAx" in s:
        raise RuntimeError(f"{cmd[0]} failed\n{s[-1200:]}\n{p.stderr.decode()[-1000:]}")
    return s


def audit(root, dual):
    shutil.copyfile(HERE / "lean-toolchain", root / "lean-toolchain")
    version = run(root, "lean", "--version").strip()
    print(version, flush=True)
    if (HERE / "lean-toolchain").read_text().split(":v")[-1].strip() not in version:
        raise RuntimeError("Use the supplied lean-toolchain.")
    names = []
    pieces = []
    for stem in PARTS:
        src = HERE / (stem + ".lean")
        code = src.read_text(encoding="utf-8")
        body = "\n".join(ln for ln in code.splitlines() if not ln.startswith("import ")).strip()
        pieces.append(f"/-! ## {stem} -/\n{body}")
        ns = re.search(r"^namespace (\S+)", code, re.M)[1]
        if re.search(r"\b(sorry|admit|native_decide|axiom)\b", code):
            raise RuntimeError("Unexpected proof token")
        local = [ns + "." + n for n in re.findall(r"^theorem (\w+)", code, re.M)]
        names.extend(local)
        shutil.copyfile(src, root / src.name)
        run(root, "lean", "-j1", "-DwarningAsError=true", "-o", stem+".olean", src.name)
        print(f"{src.name}  {len(local)} public theorems", flush=True)
    standalone = HERE / "PitchAndWeld.lean"
    content = standalone.read_text(encoding="utf-8")
    start = content.index("/-! ## Bench -/")
    if content[start:].strip() != "\n\n".join(pieces):
        raise RuntimeError("Standalone Lean body differs from the modules")
    shutil.copyfile(standalone, root / standalone.name)
    run(root, "lean", "-j1", "-DwarningAsError=true", standalone.name)
    src = "import Joint\n" + "".join("#print axioms "+n+"\n" for n in names)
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
    from exhaustive import check
    check()
    observed = 0
    for n in range(1,9):
        observed_sets = {}
        for lo,hi in product(range(1 << n),repeat=2):
            key = (lo.bit_count(),hi.bit_count())
            observed_sets.setdefault(key,set()).add((hi & ~lo).bit_count())
        for (lo,hi), got in observed_sets.items():
            expected = set(range(max(0,hi-lo),min(hi,n-lo)+1))
            if got != expected:
                raise AssertionError((n,lo,hi,got))
            observed += 1
    print(f"Audience pairing range checked for all {observed} totals on panels of 1 to 8.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--dual", action="store_true", help="also check one export with both proof readers")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as temp:
        audit(Path(temp), args.dual)
    census()
