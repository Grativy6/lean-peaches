"""Compile a chosen proof and its imports, or the entire two-room collection."""
import argparse
from collections import Counter
from hashlib import sha256
from pathlib import Path
import json
import os
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
LAB = HERE.parent
ROOT = LAB.parents[1]


def plan(targets):
    files = {}
    index = json.loads((HERE / "sources.json").read_text(encoding="utf8"))
    if Counter(x.split("/")[0] for x in index) != {"a": 29, "b": 106}:
        raise ValueError("Incomplete room index")
    for item in index.values():
        path = LAB / item["source"]
        if sha256(path.read_bytes()).hexdigest() != item["sha256"]:
            raise ValueError(f"Changed source {path}")
    for folder in (LAB, LAB / "total", HERE):
        for file in sorted(folder.rglob("*.lean") if folder == HERE else folder.glob("*.lean")):
            # The single-swirl chapter has its own Reader. Only the six
            # shared fluid imports are in this replay. Reader here is B's.
            if folder == LAB and file.stem not in {"Swirl", "Motion", "Budget", "Collapse", "Transport", "Passage"}:
                continue
            if file.stem in files:
                raise ValueError(f"Ambiguous module {file.stem}")
            files[file.stem] = (file.parent, file)
    for key in ("Receipts", "Permits"):
        file = ROOT / f"CleanPeaches/Translation/{key}.lean"
        files["CleanPeaches.Translation." + key] = (ROOT, file)

    result, pending = {}, set()

    def visit(name):
        if name in result:
            return
        if name not in files or name in pending:
            raise ValueError(f"Unknown or cyclic module {name}")
        pending.add(name)
        base, path = files[name]
        for dep in re.findall(r"^(?:public )?import ([\w.]+)", path.read_text(encoding="utf8"), re.M):
            if dep.split(".")[0] not in ("Mathlib", "Lean", "Std", "Init"):
                visit(dep)
        pending.remove(name)
        result[name] = (base, path)

    for target in targets or [Path(it["source"]).stem for it in index.values()] + ["JointAudit"]:
        visit(target)
    if not targets:
        for item in index.values():
            path = LAB / item["source"]
            if result[path.stem][1] != path:
                raise ValueError(f"Wrong module for {path}")
    return result


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("modules", nargs="*", help="e.g. Net, AllPeaks, OneTotal or JointAudit")
    ap.add_argument("--list", action="store_true", help="verify source hashes and show the selected files")
    args = ap.parse_args()
    modules = plan(args.modules)
    print(f"135 room sources matched. {len(modules)} modules selected including dependencies.", flush=True)
    if args.list:
        for name, (_, path) in modules.items():
            print(name, path.relative_to(ROOT))
        return
    env = os.environ.copy()
    env.pop("LEAN_PATH", None)
    env["ELAN_TOOLCHAIN"] = (LAB / "lean-toolchain").read_text().strip()
    env.setdefault("LEAN_NUM_THREADS", "2")
    def run(*cmd):
        return subprocess.check_output(cmd, env=env, cwd=LAB, text=True, stderr=subprocess.STDOUT)
    search = run("lake", "env", sys.executable, "-c", "import os; print(os.environ['LEAN_PATH'])").strip()
    with tempfile.TemporaryDirectory(prefix="ring-rooms-") as tmp:
        env["LEAN_PATH"] = os.pathsep.join((tmp, search))
        for name, (base, path) in modules.items():
            print("Compiling", name, flush=True)
            out = Path(tmp).joinpath(*name.split(".")).with_suffix(".olean")
            out.parent.mkdir(parents=True, exist_ok=True)
            log = run("lean", "--root=" + str(base), "-DautoImplicit=false",
                      "-DwarningAsError=true", "-o", out, path)
            if "sorryAx" in log:
                raise ValueError(f"Unproved dependency reported in {name}")
            print(log, end="", flush=True)
        names = list(modules)
        checks = [["leanchecker", "--verbose"]]
        if env.get("LEAN4LEAN"):
            checks.append([env["LEAN4LEAN"], "--config:whnf=500000",
                           "--config:whnfEager=4000000", "--config:lazyDelta=12000", "--verbose"])
        for cmd in checks:
            for pos in range(0, len(names), 20):
                batch = names[pos:pos+20]
                print(Path(cmd[0]).name, pos, len(batch), flush=True)
                log = run(*cmd, *batch)
                replayed = re.findall(r"^replaying (\S+)", log, re.M)
                if sorted(replayed) != sorted(batch):
                    raise RuntimeError(f"Unexpected replay list for {batch}")
                print(log, end="", flush=True)
    print(f"Finished {len(modules)} modules with {len(checks)} checker(s).")


if __name__ == "__main__":
    try:
        main()
    except subprocess.CalledProcessError as exc:
        print(exc.output, file=sys.stderr)
        raise
