"""Check the three elevator studies offline with Python 3.10+ and the pinned Lean tools."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PARTS = {"TheLastMeter": 13, "TheMovingShadow": 38, "EveryThirdTick": 27}
AXIOMS = ("propext", "Classical.choice", "Quot.sound")


def run(root, *cmd, output=None):
    p = subprocess.run(cmd, cwd=root, env=dict(os.environ, LEAN_PATH=str(root)),
                       stdout=output or subprocess.PIPE, stderr=subprocess.PIPE)
    out = (p.stdout or b"").decode("utf-8")
    if p.returncode or p.stderr or "sorryAx" in out:
        raise RuntimeError(f"{cmd[0]} failed\n{out[-1600:]}\n{p.stderr.decode()[-1000:]}")
    return out


def public_theorems(src):
    """Read this collection's named namespaces and explicit theorem declarations."""
    code = src.read_text(encoding="utf-8")
    if re.search(r"\b(sorry|admit|native_decide|axiom)\b", code):
        raise RuntimeError(f"Unexpected proof token in {src.name}")
    stack, declarations = [], {}
    for number, line in enumerate(code.splitlines(), 1):
        match = re.match(r"^\s*(namespace|end|theorem)\s+([\w.']+)", line)
        if not match:
            continue
        kind, name = match.groups()
        if kind == "namespace":
            stack.append(name)
        elif kind == "end":
            if not stack or stack.pop() != name:
                raise RuntimeError(f"Unmatched end in {src.name} at line {number}")
        else:
            declarations[".".join([*stack, name])] = number
    if stack or len(declarations) != PARTS[src.stem]:
        raise RuntimeError(f"Review the public theorem manifest for {src.name}")
    return declarations


def axiom_report(root, names):
    source = "".join(f"import {stem}\n" for stem in PARTS)
    source += "".join(f"#print axioms {name}\n" for name in names)
    (root / "Audit.lean").write_text(source, encoding="utf-8")
    out = run(root, "lean", "-j1", "-DwarningAsError=true", "-o", "Audit.olean", "Audit.lean")
    recorded = {}
    for line in out.splitlines():
        match = re.fullmatch(
            r"'(.+)' (?:does not depend on any axioms|depends on axioms: \[([^]]+)\])", line)
        if not match:
            raise RuntimeError(line)
        name, used = match.groups()
        deps = set(used.split(", ")) if used else set()
        if deps.difference(AXIOMS) or name in recorded:
            raise RuntimeError(line)
        recorded[name] = deps
    if set(recorded) != set(names) or len(recorded) != len(names):
        raise RuntimeError("The combined theorem manifest does not match Lean's report")
    return recorded


def dual_check(root, names):
    target = root / "proof.ndjson"
    with target.open("wb") as stream:
        run(root, "leanexport", "Audit", "--", *names, output=stream)
    digest = hashlib.sha256(target.read_bytes()).hexdigest()
    print("Shared Lean export SHA-256", digest, flush=True)
    first = run(root, "leanchecker", "--from-export", target.name)
    if "Lean default kernel accepts" not in first:
        raise RuntimeError("Unexpected kernel output")
    print(first.strip(), flush=True)
    second = run(root, "lean4lean", "-v", "--import", target.name)
    added = {line.split("adding thmDecl ", 1)[1].split()[0]
             for line in second.splitlines() if "adding thmDecl " in line}
    if set(names) - added or digest != hashlib.sha256(target.read_bytes()).hexdigest():
        raise RuntimeError("Second reader mismatch")
    print(f"lean4lean checked the same export including all {len(names)} public theorems.")


def audit(root, dual):
    pin = root / "lean-toolchain"
    shutil.copyfile(HERE / pin.name, pin)
    version = run(root, "lean", "--version").strip()
    print(version, flush=True)
    expected = pin.read_text().strip().removeprefix("leanprover/lean4:v")
    if not version.startswith(f"Lean (version {expected},"):
        raise RuntimeError("Use the supplied lean-toolchain.")
    parts = {}
    for stem in PARTS:
        src = root / f"{stem}.lean"
        shutil.copyfile(HERE / src.name, src)
        parts[src] = public_theorems(src)
        run(root, "lean", "-j1", "-DwarningAsError=true", "-o", stem + ".olean", src.name)
    names = [name for part in parts.values() for name in part]
    deps = axiom_report(root, names)
    print("All three files compiled with warnings as errors and imported together.")
    print(f"Checked {len(names)} public theorems. {sum(not d for d in deps.values())} use no axioms.")
    if dual:
        dual_check(root, names)
    print("\nAxiom key    P = propext    C = Classical.choice    Q = Quot.sound    - = absent")
    for src, declarations in parts.items():
        print(f"\n{src.name}  {len(declarations)} public theorems")
        print("Source SHA-256", hashlib.sha256(src.read_bytes()).hexdigest())
        print("Line  PCQ  Theorem")
        for name, number in declarations.items():
            flags = "".join(k if a in deps[name] else "-" for k, a in zip("PCQ", AXIOMS))
            print(f"{number:4}  {flags}  {name}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--dual", action="store_true", help="check one export with both proof readers")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as temp:
        audit(Path(temp), args.dual)
    print("\nIndependent finite checks with check_examples.py", flush=True)
    subprocess.run([sys.executable, "-B", "check_examples.py"], cwd=HERE, check=True)
