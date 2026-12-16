"""Compile the address-budget theorem in isolation and replay the chapter's public theorems."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BASE = ROOT / "openai-math"
PREV = HERE.parent / "prime-frontier"
SUPPORT = ["Support", "Strips", "Exchange"]
SPACE = ["FirstColumn", "Window"]
HANDLE = ["Neighbors", "ExactMove", "Catch", "Address"]
RECEIPTS = ["CleanPeaches.Translation.Receipts"]
STEPS = "ReadRule HitMenu Largest Blind Cheap GapOnly Visible Greedy Tickets PlainPrice SmallTable Profiles Afterward OneSwap AllMenus Twelve".split()


def root(name):
    if name in RECEIPTS:
        return ROOT
    if name in SUPPORT:
        return PREV
    if name in SPACE:
        return HERE.parent / "prime-space"
    if name in HANDLE:
        return HERE.parent / "prime-handle"
    return HERE


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--both", action="store_true", help="Check the same export with lean4lean too")
    parser.add_argument("--intervals", action="store_true", help="Only the interval and prime count arguments")
    args = parser.parse_args()
    inherited = RECEIPTS + SUPPORT + SPACE + HANDLE
    chapter = STEPS[:3] if args.intervals else STEPS
    top = "Largest" if args.intervals else "Twelve"
    goal = "PrimeWorkshop.Column.read_price" if args.intervals else "PrimeWorkshop.Column.optimal_menu"
    expected = 28 if args.intervals else 102
    env = os.environ.copy()
    env.pop("LEAN_PATH", None)
    env["ELAN_TOOLCHAIN"] = (BASE / "lean-toolchain").read_text().strip()
    show = ["lake", "env", sys.executable, "-c", "import os; print(os.environ['LEAN_PATH'])"]
    search = subprocess.check_output(show, cwd=BASE, env=env, text=True).strip()

    with TemporaryDirectory(prefix="pascal-") as tmp:
        work = Path(tmp)
        env["LEAN_PATH"] = os.pathsep.join([tmp, search])

        def output(*cmd):
            return subprocess.check_output(cmd, cwd=work, env=env, text=True)

        names = []
        for mod in inherited + chapter:
            rel = Path(*mod.split("."))
            path = root(mod) / rel.with_suffix(".lean")
            target = work / rel.with_suffix(".olean")
            target.parent.mkdir(parents=True, exist_ok=True)
            print("Compiling", mod, flush=True)
            subprocess.run(["lean", "--root=" + str(root(mod)), "-DautoImplicit=false",
                            "-DwarningAsError=true", "-DmaxHeartbeats=4000000",
                            "-o", target, path], cwd=work, env=env, check=True)
            if mod in chapter:
                src = path.read_text(encoding="utf-8")
                ns, = re.findall(r"^namespace ([\w.]+)", src, re.M)
                names.extend(ns+"."+x for x in re.findall(r"^theorem (\w+)", src, re.M))

        if len(set(names)) != expected or len(names) != expected or goal not in names:
            raise RuntimeError("Unexpected theorem list")
        report = work / "AuditColumn.lean"
        report.write_text("import "+top+"\n"+"".join("#print axioms "+n+"\n" for n in names), encoding="utf-8")
        audit = output("lean", report)
        seen = set()
        for name, deps in re.findall(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])", audit):
            if set(filter(None, deps.split(", "))) - {"propext", "Classical.choice", "Quot.sound"}:
                raise RuntimeError("Unexpected axiom on "+name)
            seen.add(name)
        if seen != set(names):
            raise RuntimeError("Incomplete axiom report")
        print("Axiom check passed for", len(seen), "theorems", flush=True)
        lean_dir = Path(output("lean", "--print-prefix").strip()) / "bin"
        env["PATH"] = os.pathsep.join([str(lean_dir), env["PATH"]])
        export = work / "pascal.ndjson"
        with export.open("wb") as out:
            subprocess.run(["leanexport", top, "--", *names], cwd=work, env=env,
                           stdout=out, check=True)
        print("Export SHA-256", hashlib.sha256(export.read_bytes()).hexdigest(), flush=True)
        subprocess.run(["leanchecker", "--from-export", export], cwd=work, env=env, check=True)
        if args.both:
            log = output("lean4lean", "-v", "--import", export)
            missing = {"adding thmDecl "+n for n in names} - set(log.splitlines())
            if missing:
                raise RuntimeError("Missing theorems in lean4lean: "+repr(sorted(missing)))
            print(log.splitlines()[-1])
        print("Accepted", len(names), "named theorems with", "both checkers" if args.both else "leanchecker")


if __name__ == "__main__":
    main()
