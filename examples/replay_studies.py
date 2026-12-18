"""Replay one offline study with pinned Lean. See examples/STUDIES.md."""
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
MUSIC = "prime-music"
PRIMES = [(MUSIC, "SixBeats", "SixBeats", 10), (MUSIC, "PrimeRhythm", "PrimeRhythm", 38)]
SHELLS = PRIMES + [(MUSIC, "PrimeShells", "PrimeShells", 19)]
WIDTHS = PRIMES + [(MUSIC, "RoomFor54", "RoomFor54", 36),
                   (MUSIC, "ResidueMasks", "MoreRoom", 1),
                   (MUSIC, "RoomFor630", "MoreRoom", 18),
                   (MUSIC, "OffsetTest", "LocalTest", 5)]
CHAIR = [("chair", "Handoff", "Chair", 40)]
VOTES = CHAIR + [("chorus", "Chorus", "Chorus", 47)]
STUDIES = {
    MUSIC: SHELLS,
    "widths": WIDTHS,
    "resume": SHELLS + [("resume", "KeepGoing", "KeepGoing", 39), ("resume", "Echo", "Echo", 6)],
    "chair": CHAIR + [("chair", "Erasure", "Chair.Loss", 26), ("chair", "Privacy", "Chair.Privacy", 9)],
    "votes": VOTES,
    "solids": VOTES + [("solids", "Solids", "OrchardSolids", 22)],
    "chorus": VOTES + [("chorus", "HistorySimplex", "HistorySimplex", 13),
                       ("chorus", "Geometry", "Chorus.Geometry", 25)],
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def run(args, root):
    env = dict(os.environ)
    paths = [str(root)]
    if args.study in ("chorus", "solids"):
        paths += [str(Path(p).resolve()) for p in env.get("LEAN_PATH", "").split(os.pathsep) if p]
    env["LEAN_PATH"] = os.pathsep.join(paths)

    def call(*cmd, dest=None):
        result = subprocess.run(cmd, cwd=root, env=env, text=True, encoding="utf-8",
                                stdout=dest or subprocess.PIPE, stderr=subprocess.STDOUT)
        if result.returncode:
            if dest:
                dest.flush()
                print(Path(dest.name).read_text(encoding="utf-8", errors="replace")[-1800:])
            else:
                print(result.stdout[-3000:])
            result.check_returncode()
        return (result.stdout or "").strip()

    print(call("lean", "--version"))
    names, imports = [], []
    for directory, module, ns, size in STUDIES[args.study]:
        if module == "RoomFor630":
            spec = importlib.util.spec_from_file_location("slices", HERE / MUSIC / "batches.py")
            batches = importlib.util.module_from_spec(spec)
            spec.loader.exec_module(batches)
            batches.build(root, args.jobs)
            names.append("MoreRoom.all_widths")
        src = HERE / directory / (module+".lean")
        shutil.copyfile(src, root / src.name)
        part = [ns+"."+m for m in re.findall(r"^theorem\s+(\S+)", src.read_text(encoding="utf-8"), re.M)]
        if len(part) != size or len(set(part)) != size:
            raise ValueError("Review the theorem inventory in "+module)
        names.extend(part)
        msg = call("lean", "-j1", "-DwarningAsError=true", "-o", module+".olean", src.name)
        if "sorryAx" in msg:
            raise ValueError(msg)
        print(module, size, "theorems", flush=True)
        imports.append("import "+module)
    if len(names) != len(set(names)):
        raise ValueError("Duplicate declaration name")
    audit = "\n".join(imports + ["#print axioms "+n for n in names])+"\n"
    (root/"Audit.lean").write_text(audit, encoding="utf-8")
    output = call("lean", "-j2", "-DwarningAsError=true", "-o", "Audit.olean", "Audit.lean")
    seen = set()
    for line in output.splitlines():
        if not line.startswith("'"):
            continue
        if "depends on axioms:" in line:
            if not set(line.split("[",1)[1].split("]",1)[0].split(", ")) <= ALLOWED:
                raise ValueError(line)
        elif "does not depend on any axioms" not in line:
            raise ValueError(line)
        seen.add(line.split("'")[1])
    if seen != set(names):
        raise ValueError("Missing or unexpected audit records: "+str(seen.symmetric_difference(names)))
    print("Axiom audit passed for",len(names),"named results, including imports listed above.",flush=True)
    if args.study in ("chair", "chorus", "votes"):
        case_dir = HERE / ("chair" if args.study == "chair" else "chorus")
        shutil.copyfile(case_dir/"Cases.lean", root/"Cases.lean")
        rows = json.loads(call("lean", "-j1", "-DwarningAsError=true", "--run", "Cases.lean"))
        if rows != json.loads((case_dir/"cases.json").read_text(encoding="utf-8")):
            raise ValueError("Saved examples disagree with Lean")
        print("All saved cases match Lean.",flush=True)
    if not args.both:
        return
    proof = root/"selected.ndjson"
    with proof.open("xb") as out:
        call("leanexport", "Audit", "--", *names, dest=out)
    with proof.open("rb") as f:
        print("Selected export SHA-256",hashlib.file_digest(f,"sha256").hexdigest(),flush=True)
    print(call("leanchecker", "--from-export", proof),flush=True)
    log = root/"external.log"
    with log.open("xb") as out:
        call("lean4lean", "-v", "--import", proof, dest=out)
    lines = log.read_text(encoding="utf-8").splitlines()
    actual = {line.split()[2] for line in lines if line.startswith("adding thmDecl ")}
    if set(names) - actual:
        raise ValueError("Missing from independent replay: "+str(set(names)-actual))
    print("lean4lean", lines[-1])
    print("Both checkers accepted",len(names),"named results.",flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("study", choices=STUDIES)
    parser.add_argument("--both", action="store_true", help="Also run leanchecker and lean4lean")
    parser.add_argument("--jobs", type=int, default=2, choices=[1,2,3], help="Parallel width slices")
    with TemporaryDirectory(prefix="peaches-") as tmp:
        run(parser.parse_args(),Path(tmp))
