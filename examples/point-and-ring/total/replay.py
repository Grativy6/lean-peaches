"""Check the two sufficient tests using the existing point-and-ring pin.

Use the chapter's Lake packages. Set LEAN4LEAN for a second replay in
groups of at most 20 modules. All generated objects go to temporary storage.
"""
from pathlib import Path
import os
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
LAB = HERE.parent
ROOT = LAB.parents[1]
SHARED = ["Swirl", "Motion", "Budget"]
RECEIPTS = ["CleanPeaches.Translation.Receipts", "CleanPeaches.Translation.Permits"]


def sources():
    roots = {p.stem: HERE for p in HERE.glob("*.lean")}
    roots.update(dict.fromkeys(SHARED, LAB))
    roots.update(dict.fromkeys(RECEIPTS, ROOT))
    ordered = {}

    def visit(module):
        if module in ordered:
            return
        root = roots[module]
        source = root.joinpath(*module.split(".")).with_suffix(".lean")
        for dep in re.findall(r"^(?:public )?import (\S+)", source.read_text(encoding="utf8"), re.M):
            if dep in roots:
                visit(dep)
        ordered[module] = (root, source)

    visit("OneTotal")
    if len(ordered) != 45 or set(roots) != set(ordered):
        raise ValueError("Unexpected module list in total")
    return ordered


def main():
    env = os.environ.copy()
    env.pop("LEAN_PATH", None)
    env["ELAN_TOOLCHAIN"] = (LAB / "lean-toolchain").read_text().strip()
    env.setdefault("LEAN_NUM_THREADS", "2")
    mods = sources()

    def run(*args, capture=False):
        return subprocess.run(args, env=env, cwd=LAB, check=True, text=True,
                              stdout=subprocess.PIPE if capture else None).stdout

    path = run("lake", "env", sys.executable, "-c", "import os;print(os.environ['LEAN_PATH'])",
               capture=True).strip()
    with tempfile.TemporaryDirectory(prefix="ring-total-") as tmp:
        env["LEAN_PATH"] = os.pathsep.join((tmp, path))
        for name, (root, file) in mods.items():
            out = Path(tmp).joinpath(*name.split(".")).with_suffix(".olean")
            out.parent.mkdir(parents=True, exist_ok=True)
            print("Compiling", name, flush=True)
            run("lean", f"--root={root}", "-DautoImplicit=false", "-DwarningAsError=true",
                "-o", out, file)
        run("leanchecker", "--verbose", *mods)
        if env.get("LEAN4LEAN"):
            for start in range(0, len(mods), 20):
                batch = list(mods)[start:start+20]
                text = run(env["LEAN4LEAN"], "--config:whnf=500000",
                           "--config:whnfEager=4000000", "--config:lazyDelta=12000",
                           "--verbose", *batch, capture=True)
                print(text, flush=True)
                if sorted(re.findall(r"^replaying (\S+)", text, re.M)) != sorted(batch) or not re.search(
                        r"^checked \d+ declarations", text, re.M):
                    raise RuntimeError("Unexpected independent replay result")
        print("Finished", len(mods), "modules")


if __name__ == "__main__":
    main()
