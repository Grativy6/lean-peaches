"""Replay the fixed-width proofs from source using the project's loaded Lake environment."""
import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess as sp
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BASE = "CleanPeaches.Translation.Receipts"
FINITE = ["CleanPeaches.Translation.OverlapBits", "CleanPeaches.Translation.SeparateReports",
          "Seventeen"]
FLAGS = ["--root=.", "-j1", "--tstack=400000", "-DwarningAsError=true",
         "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
         "-DmaxSynthPendingDepth=3", "-DmaxHeartbeats=4000000"]


def source(name):
    path = Path(*name.split(".")).with_suffix(".lean")
    return (ROOT if name.startswith("CleanPeaches.") else HERE) / path


def claims(file):
    text = file.read_text(encoding="utf-8")
    ns, = re.findall(r"^namespace ([\w.]+)", text, re.M)
    return [ns + "." + n for n in re.findall(r"^(?:theorem|lemma) ([\w.]+)", text, re.M)]


def replay(tmp, finite, both):
    env = dict(os.environ, ELAN_TOOLCHAIN=(ROOT / "lean-toolchain").read_text().strip(),
               LEAN_NUM_THREADS="2")
    paths = env.get("LEAN_PATH") or sp.check_output(
        ["lake", "env", "python3", "-c", "import os;print(os.environ['LEAN_PATH'])"],
        cwd=ROOT, env=env, text=True).strip()
    env["LEAN_PATH"] = os.pathsep.join([str(tmp)] + [
        str(Path(p).resolve()) for p in paths.split(os.pathsep) if p])
    prefix = sp.check_output(["lean", "--print-prefix"], cwd=ROOT, env=env, text=True).strip()
    env["PATH"] = os.pathsep.join([str(Path(prefix) / "bin"), env["PATH"]])

    def run(*args, **kw):
        return sp.run(args, env=env, cwd=tmp, check=True, **kw)

    def read(*args, **kw):
        return run(*args, stdout=sp.PIPE, text=True, **kw).stdout

    modules = [BASE, *FINITE] + ([] if finite else ["DiagramBits"])
    names = []
    print(read("lean", "--version").strip(), flush=True)
    for name in modules:
        dest = Path(*name.split(".")).with_suffix(".lean")
        (tmp / dest).parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(source(name), tmp / dest)
        print("Compiling", name, flush=True)
        run("lean", *FLAGS, "-o", dest.with_suffix(".olean"), dest)
        if name != BASE:
            names.extend(claims(tmp / dest))
    if len(names) != len(set(names)) or len(names) != (17 if finite else 25):
        raise ValueError("Unexpected theorem inventory")
    audit = "".join(f"import {name}\n" for name in modules)
    audit += "".join(f"#print axioms {name}\n" for name in names)
    report = read("lean", *FLAGS, "--stdin", input=audit)
    entries = re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", report)
    if [name for name, _ in entries] != names:
        raise ValueError("Missing axiom results")
    for name, deps in entries:
        if set(deps.replace(",", " ").split()) - {"propext", "Classical.choice", "Quot.sound"}:
            raise ValueError((name, deps))
    print(report, end="")
    log = read("leanchecker", "-v", *modules)
    if sorted(re.findall(r"^replaying (\S+)", log, re.M)) != sorted(modules):
        raise ValueError("Incomplete module replay")
    print(f"Checked {len(names)} axiom lists and replayed {len(modules)} modules.", flush=True)
    if both:
        # Keep the export independent of the reconstruction.
        keys = [key for name in FINITE for key in claims(source(name))]
        path = tmp / "finite.ndjson"
        with path.open("wb") as stream:
            run("leanexport", "Seventeen", "--", *keys, stdout=stream)
        run("leanchecker", "--from-export", path)
        log = read("lean4lean", "-v", "--import", path)
        if not {"adding thmDecl " + name for name in keys} <= set(log.splitlines()):
            raise ValueError("Incomplete second checker inventory")
        print(f"Both checkers accepted {len(keys)} finite results.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--finite", action="store_true", help="skip the RH diagram client")
    parser.add_argument("--both", action="store_true", help="also export finite results to lean4lean")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="overlap-") as folder:
        replay(Path(folder), args.finite, args.both)
