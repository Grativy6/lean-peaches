"""Compile and kernel-replay the remainder results against pinned Mathlib."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
HERE = Path(__file__).resolve().parent
TILES = ('Cutoff', 'Answers', 'Pair', 'Crossing', 'Upgrade', 'Sparse', 'Table', 'Block')
MODULES = ("CleanPeaches.Translation.FirstDifferent", "CleanPeaches.Translation.Continuation",
           "CleanPeaches.Translation.Residue", "CleanPeaches.Translation.ResidueTravel",
           "CleanPeaches.Translation.ResidueMinimum", "CleanPeaches.Translation.ResidueUse",
           "NextPower", "Shape", "Transfer", "PrimeTest", "Originals", "Cover", "Loss",
           "Classes", "Copies", "Sources", "OriginalTravel", "Uncertain", "Four", "Quota", "Expand",
           "JointTravel", *TILES, "Audit")


def main():
    # The small Mathlib-only environment uses the same Lean and Mathlib pins.
    base = ROOT / "openai-math"
    env = os.environ.copy()
    env.pop("LEAN_PATH", None)
    env["ELAN_TOOLCHAIN"] = (base / "lean-toolchain").read_text().strip()
    cmd = ["lake", "env", sys.executable, "-c", "import os; print(os.environ['LEAN_PATH'])"]
    search = subprocess.check_output(cmd, cwd=base, text=True, env=env).strip()
    with tempfile.TemporaryDirectory(prefix="remainders-") as tmp:
        env["LEAN_PATH"] = os.pathsep.join([tmp,search])
        for name in MODULES:
            root = ROOT if name.startswith("CleanPeaches.") else HERE
            if name in TILES:
                root = HERE / "prime-only"
            rel = Path(*name.split("."))
            out = Path(tmp) / rel.with_suffix(".olean")
            out.parent.mkdir(parents=True,exist_ok=True)
            subprocess.run(["lean", "--root="+str(root), "-DautoImplicit=false",
                            "-DwarningAsError=true", "-DmaxHeartbeats=4000000",
                            "-o", out, root / rel.with_suffix(".lean")],
                           cwd=base,env=env,check=True)
        subprocess.run(["leanchecker","--verbose",*MODULES],cwd=tmp,env=env,check=True)


if __name__ == "__main__":
    main()
