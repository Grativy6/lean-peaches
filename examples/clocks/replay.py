"""Check the optional cross-project theorems with the Collatz toolchain.

Run python3 examples/clocks/replay.py /path/to/lean-collatz after
preparing the pinned Collatz dependencies. The four examples also
run independently with Lean alone.
"""
import argparse
import hashlib
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
REV = "86459af651713c17445e02a44512765856b30f94"
DIGEST = "0727b304d607a31c8a4c1e24261039e40c7fc8571dde146f9e059e8cbf92b200"
CLAIMS = {
    "Verbs": ["Verbs.one_s", "Verbs.fails_in_reverse", "Verbs.both_directions"],
    "Initials": ["EEEOEEE.no_phantom_Es", "EEEOEEE.same_letters",
                 "EEEOEEE.round_trip", "EEEOEEE.two_marks", "EEEOEEE.finish137",
                 "EEEOEEE.specimen", "Initials.exact_time"],
    "ClockEvidence": ["ClockEvidence.open_at_forty", "ClockEvidence.clock_suffices",
                      "ClockEvidence.finish_suffices", "ClockEvidence.answer137"],
    "VisitorCardProof": ["VisitorCardProof.seen", "VisitorCardProof.exact_scope",
                         "VisitorCardProof.nine", "VisitorCardProof.ten"],
    "PairDelayProof": ["PairDelayProof.ordinary", "PairDelayProof.later",
                       "PairDelayProof.power_read", "PairDelayProof.at89", "PairDelayProof.at137",
                       "PairDelayProof.one_bit", "PairDelayProof.missing"],
}


def verify_sources(project):
    manifest = (project / "SHA256SUMS").read_bytes()
    if hashlib.sha256(manifest).hexdigest() != DIGEST:
        raise SystemExit(f"Expected the source manifest at lean-collatz {REV}")
    for line in manifest.decode().splitlines():
        digest, name = line.split("  ", 1)
        if hashlib.sha256((project / name).read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Source mismatch in {name}")


def audit(module, claims):
    names = ", ".join(f"``{name}" for name in claims)
    return f"""import Lean
import {module}
open Lean Elab Command in
run_cmd do
  for claim in [{names}] do
    let deps ← collectAxioms claim
    for ax in deps do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{{claim}} relies on unexpected {{ax}}"
    logInfo m!"{{claim}} | {{deps}}"
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("collatz", type=Path)
    parser.add_argument("--fetch-cache", action="store_true", help="Fetch only the imported Mathlib modules")
    args = parser.parse_args()
    project = args.collatz.resolve()
    verify_sources(project)
    env = os.environ.copy()
    env.pop("LEAN_PATH", None)
    env["ELAN_TOOLCHAIN"] = (project / "lean-toolchain").read_text().strip()
    env.setdefault("LEAN_NUM_THREADS", "2")

    def run(*args):
        subprocess.run(args, cwd=project, env=env, check=True)

    if args.fetch_cache:
        imports = {line.split()[1] for src in (project / "CollatzMarks").rglob("*.lean")
                   for line in src.read_text(encoding="utf-8").splitlines()
                   if line.startswith("import Mathlib.")}
        run("lake", "exe", "cache", "get", *sorted(imports))
    run("lake", "build", "+CollatzMarks.Beyond.Logarithm", "+CollatzMarks.Route")
    search = subprocess.check_output(["lake", "env", sys.executable,
                                      "-c", "import os; print(os.environ['LEAN_PATH'])"],
                                     cwd=project, env=env, text=True).strip()
    with tempfile.TemporaryDirectory(prefix="peaches-clocks-") as dest:
        tmp = Path(dest)
        env["LEAN_PATH"] = os.pathsep.join((dest, search))

        def build(base, module):
            out = tmp / (module + ".olean")
            out.parent.mkdir(exist_ok=True, parents=True)
            run("lean", f"--root={base}", "-DwarningAsError=true", "-o", out,
                base / (module + ".lean"))

        for module in ["CleanPeaches/Translation/Receipts", "CleanPeaches/Translation/Permits"]:
            build(ROOT, module)
        for module in ["Verbs", "EEEOEEE", "PairDelay", "VisitorCard"]:
            build(HERE, module)
        for module, claims in CLAIMS.items():
            if module != "Verbs":
                build(HERE / "proofs", module)
            check = tmp / ("Audit" + module + ".lean")
            check.write_text(audit(module, claims), encoding="utf-8")
            run("lean", f"--root={tmp}", "-DwarningAsError=true", check)
        run("leanchecker", "--verbose", "CleanPeaches.Translation.Receipts",
            "CleanPeaches.Translation.Permits", "EEEOEEE", "PairDelay", "VisitorCard", *CLAIMS)
    print(f"Checked {sum(map(len, CLAIMS.values()))} declarations across {len(CLAIMS)} clients.")


if __name__ == "__main__":
    main()
