"""Compile and kernel-replay the remainder results against pinned Mathlib."""
import argparse
import os
import re
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
HERE = Path(__file__).resolve().parent
TILES = ('Cutoff', 'Answers', 'Pair', 'Crossing', 'Upgrade', 'Sparse', 'Table', 'Block')
ROUTES = ("Routes", "Cards", "Six", "Census", "Choices", "Assign", "RouteBounds",
          "RouteChoice", "PrimeRoutes", "RoutePrice", "RouteSearch", "LiveSets", "Readable",
          "FourColumns", "FiveColumns", "NineLists", "Horizon", "FirstSteps", "PriceTable",
          "Starts", "ThirtySix")
MODULES = ("CleanPeaches.Translation.FirstDifferent", "CleanPeaches.Translation.Continuation",
           "CleanPeaches.Translation.Residue", "CleanPeaches.Translation.ResidueTravel",
           "CleanPeaches.Translation.ResidueMinimum", "CleanPeaches.Translation.ResidueUse",
           "NextPower", "Shape", "Transfer", "PrimeTest", "Originals", "Cover", "Loss",
           "Classes", "Copies", "Sources", "OriginalTravel", "Uncertain", "Four", "Quota", "Expand",
           "JointTravel", *TILES, *ROUTES, "Audit")


# Only the dependencies of the row-210 theorem, in compilation order.
PRICE = ("CleanPeaches.Translation.Residue","Originals","Loss","Classes","Sources",
         "Routes","RouteBounds","PrimeRoutes","FourColumns","FiveColumns","NineLists",
         "Horizon","FirstSteps","PriceTable","Starts","ThirtySix")


def independent(tmp,env):
    """Check exactly the same selected export with both kernels."""
    audit = (HERE/"Audit.lean").read_text(encoding="utf-8")
    names = re.findall(r"``(PrimeWorkshop\.(?:Horizon|Starts|ThirtySix|FourColumns|FiveColumns)\.\w+)",audit)
    if len(names)!=66 or len(set(names))!=66 or "PrimeWorkshop.ThirtySix.count" not in names:
        raise RuntimeError("Unexpected price audit roster")
    file = Path(tmp)/"PriceAudit.lean"
    file.write_text("import ThirtySix\n"+"".join("#print axioms "+n+"\n" for n in names),encoding="utf-8")
    report = subprocess.check_output(["lean",file],cwd=tmp,env=env,text=True)
    found = set()
    for name,deps in re.findall(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",report):
        if set(filter(None,deps.split(", "))) - {"propext","Classical.choice","Quot.sound"}:
            raise RuntimeError("Unexpected axiom on "+name)
        found.add(name)
    if found!=set(names):
        raise RuntimeError("Missing axiom report")
    print(report,flush=True)
    prefix = subprocess.check_output(["lean","--print-prefix"],cwd=tmp,env=env,text=True).strip()
    env["PATH"] = str(Path(prefix)/"bin")+os.pathsep+env.get("PATH","")
    export = Path(tmp)/"price.ndjson"
    with export.open("wb") as out:
        subprocess.run(["leanexport","ThirtySix","--",*names],cwd=tmp,env=env,stdout=out,check=True)
    subprocess.run(["leanchecker","--from-export",export],cwd=tmp,env=env,check=True)
    checked = subprocess.check_output(["lean4lean","-v","--import",export],cwd=tmp,env=env,text=True)
    missing = {"adding thmDecl "+n for n in names}-set(checked.splitlines())
    if missing:
        raise RuntimeError("Missing declarations in the second check: "+str(sorted(missing)))
    print(checked.splitlines()[-1])
    print("Both checkers accepted all 66 row-210 declarations.")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--row-210",action="store_true",help="Only the price theorem and the 36 sequences, with two checkers")
    args = p.parse_args()
    # The small Mathlib-only environment uses the same Lean and Mathlib pins.
    base = ROOT / "openai-math"
    env = os.environ.copy()
    env.pop("LEAN_PATH", None)
    env["ELAN_TOOLCHAIN"] = (base / "lean-toolchain").read_text().strip()
    cmd = ["lake", "env", sys.executable, "-c", "import os; print(os.environ['LEAN_PATH'])"]
    search = subprocess.check_output(cmd, cwd=base, text=True, env=env).strip()
    with tempfile.TemporaryDirectory(prefix="remainders-") as tmp:
        env["LEAN_PATH"] = os.pathsep.join([tmp,search])
        for name in (PRICE if args.row_210 else MODULES):
            root = ROOT if name.startswith("CleanPeaches.") else HERE
            if name in TILES:
                root = HERE / "prime-only"
            elif name in ROUTES:
                root = HERE / "routes"
            rel = Path(*name.split("."))
            out = Path(tmp) / rel.with_suffix(".olean")
            out.parent.mkdir(parents=True,exist_ok=True)
            subprocess.run(["lean", "--root="+str(root), "-DautoImplicit=false",
                            "-DwarningAsError=true", "-DmaxHeartbeats=4000000",
                            "-o", out, root / rel.with_suffix(".lean")],
                           cwd=base,env=env,check=True)
        if args.row_210:
            independent(tmp,env)
        else:
            subprocess.run(["leanchecker","--verbose",*MODULES],cwd=tmp,env=env,check=True)


if __name__ == "__main__":
    main()
