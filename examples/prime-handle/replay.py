"""Compile the prime-handle theorem in isolation and replay the chapter's public theorems."""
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
PREV = HERE.parent / "prime-frontier"
PRIOR = ["Support", "Strips", "Exchange"]
MASKS = "Digits Masks Bands Walk Reached Closure Size PrimeTable Slots".split()
SPACE = "FirstColumn Window ReadPrime Signature FlatPrice".split()
CORE = ["CleanPeaches.Translation.Receipts"] + PRIOR + SPACE[:2]
ADDRESS = "Neighbors ExactMove Catch Address".split()
MORE = "ThirtyFive Spacing Realize ThreeTargets".split()
ROW = "Sixth TestPool Eleven MissingSlot Prices Schedule Return".split()


def root(name):
    if name.startswith("CleanPeaches."):
        return ROOT
    if name in INPUTS:
        return OLD if name in INPUTS[1:5] else OLD / "routes"
    if name in PRIOR or name in MASKS:
        return PREV
    if name == "Growth":
        return PREV / "row820"
    if name in SPACE:
        return HERE.parent / "prime-space"
    return HERE


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--both", action="store_true", help="Check the same export with lean4lean too")
    choice = parser.add_mutually_exclusive_group()
    choice.add_argument("--address", action="store_true", help="Only the general results and receipt comparison")
    choice.add_argument("--apci", type=Path, metavar="INTERFACE", help="Address results plus original APCI interface")
    args = parser.parse_args()
    inherited = CORE if args.address else CORE + INPUTS + ["Growth"] + MASKS + SPACE[2:]
    chapter = ADDRESS if args.address else ADDRESS + MORE + ROW
    top = "Address" if args.address else "Return"
    goal = "PrimeWorkshop.Handle.read_both" if args.address else "PrimeWorkshop.Handle.one_panel"
    expected = 29 if args.address else 107
    if args.apci:
        source = args.apci.read_bytes().replace(b"\r\n", b"\n")
        digest = hashlib.sha256(source).hexdigest()
        if digest != "94a81ed49c32457bf40404200f8632edee1bee1784080efbaa0ae02c244f7ab4":
            raise ValueError("Expected the APCI Interface.lean edition linked in MAP.md")
        inherited = CORE
        chapter = ADDRESS + ["BridgeAPC"]
        top = "BridgeAPC"
        expected = 35
        goal = "PrimeWorkshop.APC.as_pair"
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

        if args.apci:
            # The unchanged 4.32.1 source emits a deprecation warning on 4.37.
            interface = work / "APCILeanAudit/Interface.lean"
            interface.parent.mkdir()
            interface.write_bytes(source)
            subprocess.run(["lean", "--root="+tmp, "-o", interface.with_suffix(".olean"), interface],
                           cwd=work, env=env, check=True)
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
        report = work / "AuditHandle.lean"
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
