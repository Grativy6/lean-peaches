"""Rebuild the warning workshop and replay a common proof export. No downloads."""
import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
CORE = ["NineReads", "SevenReads", "FiveReads", "Sweep"]
FULL = ["AllLimits"]
NINE = ["Window.Warning." + s for s in (
    "zero_iff one_iff two_iff three_iff five_iff seven_iff nine_iff nine_test "
    "nine_power_cases nineteen_prices tenth_swap Odd.divisor Odd.finite_test "
    "Probes.read_nine Probes.no_pair Probes.no_low_triple"
).split()] + ["Window.K.exact_bits", "Window.K.guarded_wire", "Window.K.fast_eq_wire"]
ALL = NINE + ["Window.Warning." + s for s in (
    "four_iff six_iff eight_iff eight_power_cases seventeen_prices ninth_swap "
    "warning_map halfway_exceptions binomial_map guard_fails_iff"
).split()] + ["Eight.high_impossible", "Eight.lost_at_seventeen", "Eight.pivot_width"]


def need(ok, message):
    if not ok:
        raise ValueError(message)


def sha(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def inventory():
    # Reject ambiguous import names across the per-study folders.
    paths = {}
    for path in sorted(ROOT.rglob("*.lean")):
        if any(part.startswith(".") for part in path.relative_to(ROOT).parts):
            continue
        if path.name == "Labels.lean":
            continue
        need(path.stem not in paths, f"Duplicate module {path.stem}")
        paths[path.stem] = path
    return paths


def order(paths, roots):
    modules = []
    active = set()

    def visit(name):
        if name in modules:
            return
        need(name not in active, f"Circular imports at {name}")
        active.add(name)
        for mod in re.findall(r"^import (\S+)", paths[name].read_text(encoding="utf8"), re.M):
            if not mod.startswith("Mathlib."):
                visit(mod)
        modules.append(name)
        active.remove(name)

    for name in roots:
        visit(name)
    return modules


def pins(paths):
    return {p.relative_to(ROOT).as_posix(): sha(p) for p in paths.values()}


def verify(core=False, compile_only=False):
    paths = inventory()
    expected = json.loads((ROOT/"inputs.json").read_bytes())
    need(pins(paths) == expected, "Chapter source hashes differ")
    roots, targets = (CORE, NINE) if core else (FULL, ALL)
    modules = order(paths, roots)
    need(core or set(modules) == set(paths), "Unreachable proof files")
    print("Matched", len(paths), "source files. Rebuilding", len(modules), flush=True)
    with tempfile.TemporaryDirectory(prefix="warning-replay-") as tmp:
        d = Path(tmp)
        shutil.copyfile(ROOT/"lean-toolchain", d/"lean-toolchain")
        env = dict(os.environ)
        deps = [] if core else [str(Path(p).resolve()) for p in
            env.get("LEAN_PATH", "").split(os.pathsep) if p]
        env["LEAN_PATH"] = os.pathsep.join([tmp, *deps])

        def run(*args):
            p = subprocess.run(args, cwd=d, env=env, timeout=1600, stdin=subprocess.DEVNULL,
                               stdout=subprocess.PIPE, stderr=subprocess.PIPE)
            out = p.stdout.decode("utf8")
            if p.returncode or p.stderr or "sorryAx" in out:
                raise RuntimeError(f"{args[:4]} {p.returncode}\n{out[-4000:]}\n{p.stderr[-1800:]}")
            return out

        version = run("lean", "--version").strip()
        need("version 4.37.0-rc1," in version, "See lean-toolchain")
        print(version, flush=True)
        audited = {}
        for name in modules:
            f = paths[name]
            shutil.copyfile(f, d/f.name)
            need(sha(d/f.name) == expected[f.relative_to(ROOT).as_posix()], f.name)
            out = run("lean", "-j2", "-DwarningAsError=true", "-o", name+".olean", f.name)
            for decl, used in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", out):
                axioms = used.split(", ") if used else []
                need(set(axioms) <= ALLOWED, (decl, axioms))
                if decl in targets:
                    audited[decl] = axioms
            print("Compiled", name, flush=True)
        need(set(audited) == set(targets), f"Missing axiom reports {set(targets)-set(audited)}")
        record = dict(lean=version, modules=modules, targets=targets, axioms=audited,
                      inputs_sha256=sha(ROOT/"inputs.json"))
        if compile_only:
            print("PASS compilation and axiom audit only", len(audited))
            return record
        proof = d/"proof.ndjson"
        with proof.open("xb") as out:
            subprocess.run(["leanexport", *roots, "--", *targets], env=env, cwd=d, stdout=out,
                           stdin=subprocess.DEVNULL, check=True, timeout=1200)
        before = sha(proof)
        print("Export", proof.stat().st_size, before, flush=True)
        first = run("leanchecker", "--from-export", proof.name).strip()
        need("Lean default kernel accepts" in first, first)
        print(first, flush=True)
        second = run("lean4lean", "-v", "--import", proof.name).splitlines()
        loaded = {s.split("adding thmDecl ", 1)[1].split()[0] for s in second if "adding thmDecl " in s}
        need(set(targets) <= loaded and second[-1].startswith("checked "), "Incomplete second replay")
        need(before == sha(proof), "Export changed between replays")
        print(second[-1], flush=True)
        record.update(export_sha256=before, export_bytes=proof.stat().st_size,
                      readers=[first, second[-1]])
        print("PASS", len(audited), "targets, both readers")
        return record


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--core", action="store_true", help="Core subset including nine, no Mathlib")
    parser.add_argument("--compile-only", action="store_true", help="Skip both export readers")
    parser.add_argument("--save", type=Path, help="Write a new comparison record")
    args = parser.parse_args()
    old = ROOT/("core-replay.json" if args.core else "replay.json")
    baseline = json.loads(old.read_bytes()) if old.is_file() else None
    result = verify(args.core, args.compile_only)
    if baseline:
        for k in ("modules", "targets", "axioms", "inputs_sha256"):
            need(baseline[k] == result[k], "Rebuild differs in " + k)
        if not args.compile_only:
            print("Same export as the recorded run:", baseline["export_sha256"] == result["export_sha256"])
    if args.save:
        with args.save.open("x", encoding="utf8") as f:
            print(json.dumps(result, indent=2), file=f)
