"""Check the prime example and the two receipt imports against pinned Mathlib."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
MODULES = ("CleanPeaches.Translation.Receipts", "CleanPeaches.Translation.Permits",
           "examples.paired.Trace", "examples.paired.Follow", "examples.paired.Sides", "examples.paired.Pascal")


def main():
    # The small Mathlib-only environment uses the same Lean and Mathlib pins.
    base = ROOT / "openai-math"
    env = os.environ.copy()
    env.pop("LEAN_PATH", None)
    env["ELAN_TOOLCHAIN"] = (base / "lean-toolchain").read_text().strip()
    cmd = ["lake", "env", sys.executable, "-c", "import os; print(os.environ['LEAN_PATH'])"]
    search = subprocess.check_output(cmd, cwd=base, text=True, env=env).strip()
    with tempfile.TemporaryDirectory(prefix="paired-marks-") as tmp:
        env["LEAN_PATH"] = os.pathsep.join([tmp,search])
        for name in MODULES:
            rel = Path(*name.split("."))
            out = Path(tmp) / rel.with_suffix(".olean")
            out.parent.mkdir(parents=True,exist_ok=True)
            subprocess.run(["lean", "--root="+str(ROOT), "-DautoImplicit=false",
                            "-DwarningAsError=true", "-DmaxHeartbeats=4000000",
                            "-o", out, ROOT / rel.with_suffix(".lean")],
                           cwd=base,env=env,check=True)
        subprocess.run(["leanchecker","--verbose",*MODULES],cwd=tmp,env=env,check=True)


if __name__ == "__main__":
    main()
