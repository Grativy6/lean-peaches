"""Compile the the full distance criterion and surviving-counter studies in isolation and replay the chapter's public theorems."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BASE = ROOT / "openai-math"
CORE = "Coverage Margins Peel Binary Equality TwoSpare First Spectrum FullRange Interior Unique".split()
EXTRA = ("OneLoss LastWeight GridSum MissingPair TwoHoles PrimeReading LastSplit ThreeShapes "
         "Twice SixSteps PrimeBlind PrimeTicket FirstPrices").split()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--both", action="store_true", help="Check the same export with lean4lean too")
    args = parser.parse_args()
    previous = "Omissions Counts ModSeven LastDigit Separate AllModuli Silent Questions Fixed Before".split()
    replies = ("Replies Distance Marks Game Batches Keys Menu Costs Block Hold Necessary Pack "
               "Rounds AfterPrime Nine Targets Pairing").split()
    one = "Triad Scores GamePrice Account OneFixed Client".split()
    mail = ("Mail Shapes TwoBits TwoPairs Guard Deal FirstList Exact Prices Attempts Addresses "
            "Endpoints Postcard Slip").split()
    cuts = ("FourAddresses PriceOfFour StoredRank RankFormula Landmarks Replacement Mirror "
            "FourWitnesses ExactPrice RequiredPair RequiredEnd ThreeMenus WholePasses").split()
    cut_deps = replies + one + mail + cuts
    last_rooms = "Handoff Traces Offset Pair Recover Middle Late Threshold SevenBins FourLost After".split()
    last = ("Tally TightGroups Spare Disagreements Rule MixedShapes Menus Pieces Decompose "
           "Catalogue MixedPrices Relay DistanceFour QuarterPrice SmallRow Slot").split()
    rooms = "Window Deficit Counter Signed Range Tag Bins Merges Ceiling Transport Dial".split()
    our = ("Windows Reserves Corners Slide AllDistances EndPrice Alternating Attain EndOptimum "
           "TakeApart Relays Removal Assembly DoublePiece Sixteen CountSixteen "
           "Saturation ForcedStrip UniquePattern").split()
    chapter = rooms + our
    source = ["CleanPeaches.Translation.Receipts", "CleanPeaches.Translation.Permits"]
    top = "LadderExport"
    expected = 134
    required = {"Ladder.only_108", "Ladder.rigidity", "Ladder.classification", "Ladder.six_visits", "Ladder.best", "Ladder.first_escape",
                "Ladder.sixteen", "SevenCounters.gap21", "SevenCounters.six_suffices",
                "SevenCounters.only_shapes"}
    if set(HERE.rglob("*.lean")) != ({HERE/(m+".lean") for m in our} |
                                    {HERE/"rooms"/(m+".lean") for m in rooms}):
        raise RuntimeError("Local source roster changed")
    groups = [(ROOT, source), (HERE.parent/"binary-slices", CORE + EXTRA),
              (HERE.parent/"seven", previous), (HERE.parent/"exact-cut", cut_deps),
              (HERE.parent/"mixed"/"rooms", last_rooms), (HERE.parent/"mixed", last),
              (HERE/"rooms", rooms), (HERE, our)]
    files = [(base, name) for base, members in groups for name in members]
    if len({name for _, name in files}) != len(files):
        raise RuntimeError("Ambiguous module name")
    env = os.environ.copy()
    env.pop("LEAN_PATH", None)
    env["ELAN_TOOLCHAIN"] = (BASE / "lean-toolchain").read_text().strip()
    show = ["lake", "env", sys.executable, "-c", "import os; print(os.environ['LEAN_PATH'])"]
    search = subprocess.check_output(show, cwd=BASE, env=env, text=True).strip()

    with TemporaryDirectory(prefix="ladder-") as tmp:
        work = Path(tmp)
        env["LEAN_PATH"] = os.pathsep.join([tmp, search])

        def output(*cmd):
            return subprocess.check_output(cmd, cwd=work, env=env, text=True)

        names = []
        for root, mod in files:
            rel = Path(*mod.split("."))
            path = root / rel.with_suffix(".lean")
            target = work / rel.with_suffix(".olean")
            target.parent.mkdir(parents=True, exist_ok=True)
            print("Compiling", mod, flush=True)
            subprocess.run(["lean", "--root=" + str(root), "-DautoImplicit=false",
                            "-DwarningAsError=true", "-DmaxHeartbeats=4000000",
                            "-o", target, path], cwd=work, env=env, check=True)
            if mod in chapter:
                src = path.read_text(encoding="utf-8")
                ns = ".".join(re.findall(r"^namespace ([\w.]+)", src, re.M))
                names.extend(ns+"."+x for x in re.findall(r"^theorem ([\w.]+)", src, re.M))

        if len(set(names)) != expected or len(names) != expected or not required.issubset(names):
            raise RuntimeError("Unexpected theorem list")
        wrapper = work / (top + ".lean")
        wrapper.write_text("".join("import "+m+"\n" for m in chapter), encoding="utf-8")
        subprocess.run(["lean", "--root="+str(work), "-o", work / (top+".olean"), wrapper],
                       cwd=work, env=env, check=True)
        report = work / "AuditLadder.lean"
        report.write_text("import "+top+"\n"+"".join("#print axioms "+n+"\n" for n in names), encoding="utf-8")
        audit = output("lean", report)
        seen = set()
        for name, deps in re.findall(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])", audit):
            if set(filter(None, deps.split(", "))) - {"propext", "Classical.choice", "Quot.sound"}:
                raise RuntimeError("Unexpected axiom on "+name)
            seen.add(name)
        if seen != set(names):
            raise RuntimeError("Incomplete axiom report")
        print("Axiom check passed for", len(seen), "theorems", flush=True)
        lean_dir = Path(output("lean", "--print-prefix").strip()) / "bin"
        env["PATH"] = os.pathsep.join([str(lean_dir), env["PATH"]])
        export = work / "ladder.ndjson"
        with export.open("wb") as out:
            subprocess.run(["leanexport", top, "--", *names], cwd=work, env=env,
                           stdout=out, check=True)
        print("Export SHA-256", hashlib.sha256(export.read_bytes()).hexdigest(), flush=True)
        subprocess.run(["leanchecker", "--from-export", export], cwd=work, env=env, check=True)
        if args.both:
            log = output("lean4lean", "-v", "--import", export)
            missing = {"adding thmDecl "+n for n in names} - set(log.splitlines())
            if missing:
                raise RuntimeError("Missing theorems in lean4lean: "+repr(sorted(missing)))
            print(log.splitlines()[-1])
        print("Accepted", len(names), "named theorems with", "both checkers" if args.both else "leanchecker")


if __name__ == "__main__":
    main()
