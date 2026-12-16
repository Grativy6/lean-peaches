"""Compile the first-break theorem in isolation and replay the chapter's public theorems."""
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
OLD = ROOT / "examples/remainders"
INPUTS = "CleanPeaches.Translation.Residue Originals Loss Classes Sources Routes RouteBounds PrimeRoutes FourColumns".split()
ROW = "Growth Witness Upper Obstruction Before Five Census820 Every Counters Prices820 Repair".split()
STEPS = ("Support Strips Digits PrimeTable Masks Bands Walk Reached Closure Size Slots "
         "Guard Bridge Ordered Catalogue Earlier Exchange Triangle FirstBreak").split()


def root(name):
    if name in INPUTS:
        if name == INPUTS[0]:
            return ROOT
        return OLD if name in INPUTS[1:5] else OLD / "routes"
    return HERE / "row820" if name in ROW else HERE


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--both", action="store_true", help="Also import the same export in lean4lean")
    parser.add_argument("--triangle", action="store_true", help="Only the three-panel certificate and its dependencies")
    args = parser.parse_args()
    top = "Triangle" if args.triangle else "FirstBreak"
    goal = "PrimeWorkshop.Growth.two_never_suffice" if args.triangle else "PrimeWorkshop.Frontier.first_break"
    expected = 16 if args.triangle else 172
    examples = ["Growth", "Upper", "Triangle"] if args.triangle else ROW + STEPS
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
        for mod in INPUTS + examples:
            rel = Path(*mod.split("."))
            path = root(mod) / rel.with_suffix(".lean")
            target = work / rel.with_suffix(".olean")
            target.parent.mkdir(parents=True, exist_ok=True)
            print("Compiling", mod, flush=True)
            subprocess.run(["lean", "--root=" + str(root(mod)), "-DautoImplicit=false",
                            "-DwarningAsError=true", "-DmaxHeartbeats=4000000",
                            "-o", target, path], cwd=work, env=env, check=True)
            if mod not in INPUTS:
                src = path.read_text(encoding="utf-8")
                ns, = re.findall(r"^namespace ([\w.]+)", src, re.M)
                names.extend(ns+"."+x for x in re.findall(r"^theorem (\w+)", src, re.M))

        if len(set(names)) != expected or len(names) != expected or goal not in names:
            raise RuntimeError("Unexpected theorem list")
        report = work / "AuditFrontier.lean"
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
