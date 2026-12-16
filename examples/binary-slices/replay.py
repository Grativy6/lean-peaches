"""Compile the slice theorems in isolation and replay the chapter's public theorems."""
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
SHARED = ["Triplet", "Frontier", "Grid", "Readings"]
CORE = "Coverage Margins Peel Binary Equality TwoSpare First Spectrum FullRange Interior Unique".split()
ORDER = "Positions Offsets Recover Skeleton Boundary Rules Resolution Lift Cells Third".split()
EXTRA = ("OneLoss LastWeight GridSum MissingPair TwoHoles PrimeReading LastSplit ThreeShapes "
         "Twice SixSteps PrimeBlind PrimeTicket FirstPrices Seventeen").split()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--both", action="store_true", help="Check the same export with lean4lean too")
    parser.add_argument("--boundary", action="store_true", help="Only the general inequalities and boundary proofs")
    args = parser.parse_args()
    chapter = CORE if args.boundary else SHARED + CORE + ORDER + EXTRA
    source = [] if args.boundary else ["CleanPeaches.Translation.Receipts"]
    top = "AllSlices"
    goal = "BinarySlices.only_exception"
    expected = 53 if args.boundary else 190
    env = os.environ.copy()
    env.pop("LEAN_PATH", None)
    env["ELAN_TOOLCHAIN"] = (BASE / "lean-toolchain").read_text().strip()
    show = ["lake", "env", sys.executable, "-c", "import os; print(os.environ['LEAN_PATH'])"]
    search = subprocess.check_output(show, cwd=BASE, env=env, text=True).strip()

    with TemporaryDirectory(prefix="slices-") as tmp:
        work = Path(tmp)
        env["LEAN_PATH"] = os.pathsep.join([tmp, search])

        def output(*cmd):
            return subprocess.check_output(cmd, cwd=work, env=env, text=True)

        names = []
        for mod in source + chapter:
            rel = Path(*mod.split("."))
            root = ROOT if mod in source else HERE
            path = root / rel.with_suffix(".lean")
            target = work / rel.with_suffix(".olean")
            target.parent.mkdir(parents=True, exist_ok=True)
            print("Compiling", mod, flush=True)
            subprocess.run(["lean", "--root=" + str(root), "-DautoImplicit=false",
                            "-DwarningAsError=true", "-DmaxHeartbeats=4000000",
                            "-o", target, path], cwd=work, env=env, check=True)
            if mod in chapter:
                src = path.read_text(encoding="utf-8")
                ns = ".".join(re.findall(r"^namespace ([\w.]+)", src, re.M))
                names.extend(ns+"."+x for x in re.findall(r"^theorem ([\w.]+)", src, re.M))

        wrapper = work / "AllSlices.lean"
        wrapper.write_text("import Unique\n" if args.boundary else "import Seventeen\nimport Readings\nimport Third\n",encoding="utf-8")
        subprocess.run(["lean","--root="+str(work),"-o",work / "AllSlices.olean",wrapper],
                       cwd=work,env=env,check=True)
        if len(set(names)) != expected or len(names) != expected or goal not in names:
            raise RuntimeError("Unexpected theorem list")
        report = work / "AuditSlices.lean"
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
        export = work / "slices.ndjson"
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
