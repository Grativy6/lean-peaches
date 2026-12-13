"""Replay the prime walks in their own Lean and Mathlib environment."""

import argparse
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
TOOLS = ["CleanPeaches/Translation/Receipts", "CleanPeaches/Translation/Permits"]
LAB = ["Ribbon", "SixOrders", "Transport", "Receiver", "Lens", "Repeat", "Pairs",
       "Blocks", "Window", "Margin", "Instrument", "Audit"]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fetch-cache", action="store_true",
                        help="Get the Mathlib cache for the imports used here")
    args = parser.parse_args()
    env = os.environ.copy()
    env.pop("LEAN_PATH", None)
    env["ELAN_TOOLCHAIN"] = (HERE / "lean-toolchain").read_text().strip()
    env.setdefault("LEAN_NUM_THREADS", "1")

    def run(*command):
        subprocess.run(command, cwd=HERE, env=env, check=True)

    if args.fetch_cache:
        run("lake", "exe", "cache", "get", "Mathlib.Tactic",
            "Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic")
    search = subprocess.check_output(
        ["lake", "env", sys.executable, "-c", "import os; print(os.environ['LEAN_PATH'])"],
        cwd=HERE, env=env, text=True).strip()
    with tempfile.TemporaryDirectory(prefix="prime-ribbons-") as dest:
        env["LEAN_PATH"] = os.pathsep.join((dest, search))
        for module in TOOLS + LAB:
            base = ROOT if module in TOOLS else HERE
            out = Path(dest) / (module + ".olean")
            out.parent.mkdir(parents=True, exist_ok=True)
            run("lean", f"--root={base}", "-DautoImplicit=false", "-DwarningAsError=true",
                "-o", out, base / (module + ".lean"))
        modules = [name.replace("/", ".") for name in TOOLS + LAB]
        run("leanchecker", "--verbose", *modules)
        if env.get("LEAN4LEAN"):
            run(env["LEAN4LEAN"], "--config:whnf=500000", "--config:whnfEager=4000000",
                "--config:lazyDelta=12000", "--verbose", *modules)


if __name__ == "__main__":
    main()
