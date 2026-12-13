"""Check the optional cross-project theorems with the Collatz toolchain.

Run python3 examples/clocks/replay.py /path/to/lean-collatz after
preparing the pinned Collatz dependencies. The standalone examples also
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
REV = "16be061f3c6538be07f32427650c8d9e0d6b0791"
DIGEST = "0177af01bda2d84f0ff3fdc0116c8fbf68b9f41241d733aacd7052a6e964bf5d"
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
    "SameThrough136": [
        "SameThrough136.at137", "SameThrough136.undecided",
    ],
    "FiveChoiceProof": [
        "FiveChoiceProof.timing", "FiveChoiceProof.small", "FiveChoiceProof.precise",
        "FiveChoiceProof.enough", "FiveChoiceProof.omitted", "FiveChoiceProof.supplied",
        "FiveChoiceProof.ninth",
    ],
    "ForkReadingProof": [
        "ForkReadingProof.reads", "ForkReadingProof.alternatives", "ForkReadingProof.open_iff",
        "ForkReadingProof.one_bit",
    ],
    "GuestClockProof": [
        "GuestClockProof.unpack_odd", "GuestClockProof.domain", "GuestClockProof.verified",
        "GuestClockProof.time_safe", "GuestClockProof.fifth_iff", "GuestClockProof.unresolved",
    ],
    "EarlierScoreProof": [
        "EarlierScoreProof.trace", "EarlierScoreProof.one_more", "EarlierScoreProof.earliest",
        "EarlierScoreProof.kept", "EarlierScoreProof.checks", "EarlierScoreProof.sound",
        "EarlierScoreProof.same_receipt", "EarlierScoreProof.unresolved",
        "EarlierScoreProof.one_bit", "EarlierScoreProof.independent",
    ],
    "ThirdTritProof": [
        "ThirdTritProof.observed", "ThirdTritProof.ordinary", "ThirdTritProof.sound",
        "ThirdTritProof.collision", "ThirdTritProof.insufficient", "ThirdTritProof.rate",
        "ThirdTritProof.one_bit", "ThirdTritProof.gate", "ThirdTritProof.progress",
    ],
    "ParityTwinsProof": [
        "TwinProof.balance", "TwinProof.split_exact", "TwinProof.paired", "TwinProof.sources",
        "TwinProof.gap", "TwinProof.before", "TwinProof.repaired", "TwinProof.reader",
    ],
    "MeetingPriceProof": [
        "MeetingPriceProof.same", "MeetingPriceProof.detector", "MeetingPriceProof.visible",
        "MeetingPriceProof.signal", "MeetingPriceProof.correct", "MeetingPriceProof.verdict",
        "MeetingPriceProof.range", "MeetingPriceProof.identifies", "MeetingPriceProof.displayed",
        "MeetingPriceProof.unpriced", "MeetingPriceProof.open_at_seven",
        "MeetingPriceProof.one_bit", "MeetingPriceProof.reason",
    ],
    "OneVisitorProof": [
        "OneVisitorProof.prefixBits", "OneVisitorProof.picks", "OneVisitorProof.answer",
        "OneVisitorProof.outside", "OneVisitorProof.read", "OneVisitorProof.same_record",
        "OneVisitorProof.same_window", "OneVisitorProof.open_before", "OneVisitorProof.recovery",
        "OneVisitorProof.one_bit", "OneVisitorProof.unique",
    ],
    "ThreeClocksProof": [
        "ThreeClocksProof.six", "ThreeClocksProof.exact_time", "ThreeClocksProof.options",
        "ThreeClocksProof.outside", "ThreeClocksProof.positive", "ThreeClocksProof.negative",
        "ThreeClocksProof.open_exact",
    ],
    "DirectColumnProof": [
        "DirectColumnProof.probe_tree", "DirectColumnProof.exact", "DirectColumnProof.count",
        "DirectColumnProof.all_digits", "DirectColumnProof.yes", "DirectColumnProof.no",
        "DirectColumnProof.open_at", "DirectColumnProof.triple",
    ],
    "MovingCutProof": [
        "MovingCutProof.probe_tree", "MovingCutProof.valid", "MovingCutProof.at_zero",
        "MovingCutProof.at_one", "MovingCutProof.at_two", "MovingCutProof.at_three",
        "MovingCutProof.same", "MovingCutProof.two_options", "MovingCutProof.permits",
        "MovingCutProof.exact_open",
    ],
    "SixthTickProof": [
        "SixthTickProof.actual", "SixthTickProof.sufficient",
        "SixthTickProof.two_open",
    ],
    "FourthCardProof": [
        "FourthCardProof.back", "FourthCardProof.exact_read",
        "FourthCardProof.same_four", "FourthCardProof.pick_facts",
        "FourthCardProof.verdict", "FourthCardProof.permits",
        "FourthCardProof.exact_open",
    ],
    "FourthChanges": [
        "FourthChanges.distinct", "FourthChanges.totals",
    ],
    "VisitCardProof": [
        "VisitCardProof.output", "VisitCardProof.same_index",
        "VisitCardProof.one_bit", "VisitCardProof.samples",
        "VisitCardProof.forced_yes", "VisitCardProof.same_remainder",
        "VisitCardProof.both", "VisitCardProof.present",
        "VisitCardProof.yes_iff", "VisitCardProof.no_iff",
        "VisitCardProof.open_iff", "VisitCardProof.represented",
        "VisitCardProof.counts",
    ],
    "PriceCardProof": [
        "PriceCardProof.price", "PriceCardProof.choices",
        "PriceCardProof.all_answers", "PriceCardProof.report",
        "PriceCardProof.two", "PriceCardProof.needs_two",
        "PriceCardProof.needs_one", "PriceCardProof.needs_none",
    ],
    "SwitchForkProof": [
        "SwitchForkProof.unpack", "SwitchForkProof.scaled",
        "SwitchForkProof.length", "SwitchForkProof.place",
        "SwitchForkProof.choose", "SwitchForkProof.detected",
        "SwitchForkProof.one_bit", "SwitchForkProof.exists_visit",
        "SwitchForkProof.playback", "SwitchForkProof.open_iff",
    ],
}
PROGRAMS = [
    "EEEOEEE", "PairDelay", "VisitorCard", "FiveChoice", "ForkReading", "GuestClock",
    "EarlierScore", "ThirdTrit", "ParityTwins", "MeetingPrice", "OneVisitor", "ThreeClocks",
    "DirectColumn", "MovingCut",
    "SixthTick", "FourthCard", "VisitCard", "PriceCard", "SwitchFork",
]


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
    run("lake", "build", "CollatzMarks")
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
        build(project / "checks", "GuestClient")
        for module in ["Verbs", *PROGRAMS]:
            build(HERE, module)
        for module, claims in CLAIMS.items():
            if module != "Verbs":
                build(HERE / "proofs", module)
            check = tmp / ("Audit" + module + ".lean")
            check.write_text(audit(module, claims), encoding="utf-8")
            run("lean", f"--root={tmp}", "-DwarningAsError=true", check)
        run("leanchecker", "--verbose", "CleanPeaches.Translation.Receipts",
            "CleanPeaches.Translation.Permits", "GuestClient", *PROGRAMS, *CLAIMS)
    print(f"Checked {sum(map(len, CLAIMS.values()))} declarations across {len(CLAIMS)} clients.")


if __name__ == "__main__":
    main()
