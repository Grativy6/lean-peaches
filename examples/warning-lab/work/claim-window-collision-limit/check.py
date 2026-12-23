"""Replay from pinned sources in a fresh directory. No tool downloads."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

ROOT=Path(__file__).resolve().parent
NAMES="""TheSameDraw.flip_iff
TheSameDraw.same_word_different_odds
TheSameDraw.boundary_iff
TheSameDraw.universal_iff
TheSameDraw.sixty
TheSameDraw.redundant_source
Window.FixedPair.eval_tape
Window.FixedPair.tape_cost
Window.FixedPair.eval_substitute
Window.FixedPair.degree_sub
Window.FixedPair.samples_suffice
Window.FixedPair.excess_test
Window.FixedPair.table_test
Window.FixedPair.degree_eight
Window.FixedPair.degree_seven
Window.FixedPair.excess_correct
Window.FixedPair.universal
Window.FixedPair.row_identity
Window.FixedPair.respects
Window.FixedPair.data_respects
Window.FixedPair.reading_equation
Window.FixedPair.clear_grid
Window.FixedPair.clear_pair
Window.FixedPair.not_both
Window.FixedPair.nonzero
Window.FixedPair.denominator
Window.FixedPair.on_row
Window.FixedPair.actual
Window.FixedPair.one_candidate
Window.FixedPair.shared_positive
Window.FixedPair.Fits.lower
Window.FixedPair.Fits.same
Window.FixedPair.Fits.relate
Window.FixedPair.chord
Window.FixedPair.odd_cancel
Window.FixedPair.obstruction
Window.FixedPair.stops
Window.FixedPair.exact29
Window.FixedPair.unchanged
Window.FixedPair.const
Window.FixedPair.Apart.plus
Window.FixedPair.Apart.times
Window.FixedPair.Apart.power
Window.FixedPair.increment
Window.FixedPair.matrix
Window.FixedPair.fixed_linear
Window.FixedPair.two_rows
Window.FixedPair.local_injective
Window.FixedPair.one_input
Window.FixedPair.node_iff
Window.FixedPair.node_at
Window.FixedPair.first_condition
Window.FixedPair.offset_six
Window.FixedPair.from_offset
Window.FixedPair.same_node
Window.FixedPair.zeros
Window.FixedPair.back
Window.FixedPair.tied_iff
Window.FixedPair.strip
Window.FixedPair.paid
Window.FixedPair.bound
Window.FixedPair.exact_depth
Window.FixedPair.fixed_unties
Window.FixedPair.readings_unique
Window.FixedPair.universal_tie
Window.FixedPair.target_iff
Window.FixedPair.cost_if_two
Window.FixedPair.scaling
Window.FixedPair.plain
Window.FixedPair.scaled
Window.FixedPair.preserve_hom
Window.FixedPair.monic_reduction
Window.FixedPair.top_degree
Window.FixedPair.reduced_integral
Window.FixedPair.integral
Window.FixedPair.vanishes
Window.FixedPair.divides
Window.FixedPair.no_false_root
Window.FixedPair.defect_complete
Window.FixedPair.defect_iff
Window.FixedPair.any_precision
Window.FixedPair.fails
Window.FixedPair.turn_left
Window.FixedPair.negative
Window.FixedPair.finite_side
Window.FixedPair.target_eq
Window.FixedPair.direction
Window.FixedPair.good_range
Window.FixedPair.tape_agrees
Window.FixedPair.proper_parity
Window.FixedPair.centered_real
Window.FixedPair.test
Window.FixedPair.shows
Window.FixedPair.large_enough
Window.FixedPair.at_depth
Window.FixedPair.all_depths
Window.FixedPair.all_rows
Window.FixedPair.center_control
Window.FixedPair.member
Window.FixedPair.positive
Window.FixedPair.one_if_agree
Window.FixedPair.order_two
Window.FixedPair.at_most
Window.FixedPair.exact_two
Window.FixedPair.goes_down
Window.FixedPair.half_open
Window.FixedPair.no_return
Window.FixedPair.top_check
Window.FixedPair.start_one
Window.FixedPair.clears
Window.FixedPair.exactly_until
Window.FixedPair.actual_sequence
Window.FixedPair.separated
Window.FixedPair.compare91
Window.FixedPair.wrong_address
Window.FixedPair.at_seventeen
Window.FixedPair.at_seventy_two
Window.FixedPair.twice
Window.FixedPair.raw_row
Window.FixedPair.honest_control
Window.FixedPair.shift_tie
Window.FixedPair.row_test
Window.FixedPair.just_below
Window.FixedPair.residue_control
Window.FixedPair.choose_row
Window.FixedPair.every_threshold
DrawBatches.same_output
DrawBatches.votes_le
DrawBatches.ordered
DrawBatches.count_suffices
DrawBatches.legal_match
DrawBatches.positive
DrawBatches.between
DrawBatches.impossible
DrawBatches.necessary
DrawBatches.legal
DrawBatches.inside
DrawBatches.separated
DrawBatches.bucket
DrawBatches.works
DrawBatches.capacity_iff
DrawBatches.small_count
DrawBatches.counted
DrawBatches.play_interval
DrawBatches.recovers
DrawBatches.bits
DrawBatches.binary
DrawBatches.rounds
DrawBatches.reorder
DrawBatches.sum_bounds
DrawBatches.squeeze
DrawBatches.best
DrawBatches.distribution
DrawBatches.repeated
DrawBatches.joined
DrawBatches.spread_capacity
DrawBatches.optimal_iff
DrawBatches.more
DrawBatches.tight
DrawBatches.hundred
Window.FixedPair.what_tested
Window.FixedPair.reference
Window.FixedPair.boundary
Window.FixedPair.in_advance
Window.FixedPair.transfer
Window.FixedPair.row_schedules
Window.FixedPair.row_game
Window.FixedPair.sixty_test""".split()
ALLOWED={"propext","Classical.choice","Quot.sound"}
PRIOR={
 "Capacity": "claim-window-wisp/model/Capacity.lean",
 "KSwaps": "claim-window-k-swaps/KSwaps.lean",
 "Seven": "claim-window-warning/Seven.lean",
 "Warnings": "claim-window-warning/Warnings.lean",
 "FiveSwaps": "claim-window-five/FiveSwaps.lean",
 "SevenSwaps": "claim-window-seven/SevenSwaps.lean",
 "OddLimit": "claim-window-seven/OddLimit.lean",
 "NineSwaps": "claim-window-nine/NineSwaps.lean",
 "CenterShift": "claim-window-tilt/CenterShift.lean",
 "ToCount": "claim-window-tilt/ToCount.lean",
 "TwoRows": "claim-window-even-roots/TwoRows.lean",
 "Halves": "claim-window-even-roots/Halves.lean",
 "SquareFit": "claim-window-even-roots/SquareFit.lean",
 "Leftover": "claim-window-even-roots/Leftover.lean",
 "TailSize": "claim-window-even-roots/TailSize.lean",
 "Allowance": "claim-window-even-roots/Allowance.lean",
 "NextInteger": "claim-window-even-roots/NextInteger.lean",
 "FirstTerms": "claim-window-tilt/FirstTerms.lean",
 "TurnAt": "claim-window-tilt/TurnAt.lean",
 "CoefficientBound": "claim-window-tilt/CoefficientBound.lean",
 "TailControl": "claim-window-tilt/TailControl.lean",
 "Direction": "claim-window-tilt/Direction.lean",
 "NoDoubling": "claim-window-tilt/NoDoubling.lean",
 "Spacing": "claim-window-tilt/Spacing.lean",
 "Residues": "claim-window-tilt/Residues.lean",
 "Horner": "claim-window-tilt/Horner.lean",
 "Bands": "claim-window-tilt/Bands.lean",
 "VerifiedBands": "claim-window-tilt/VerifiedBands.lean",
 "ThresholdsHere": "claim-window-tilt/ThresholdsHere.lean",
 "RootGap": "claim-window-tilt/RootGap.lean",
 "Grid": "claim-window-tilt/Grid.lean",
 "Divisor": "claim-window-tilt/Divisor.lean",
 "PayGap": "claim-window-tilt/PayGap.lean",
 "OddMultiple": "claim-window-thirteen/OddMultiple.lean",
 "OddRows": "claim-window-thirteen/OddRows.lean",
 "Pulse": "claim-window-sixteen/Pulse.lean",
 "Column": "claim-window-sixteen/Column.lean",
 "Period": "claim-window-sixteen/Period.lean",
 "Inverse": "claim-window-sixteen/Inverse.lean",
 "Resume": "claim-window-sixteen/Resume.lean",
 "Handoff": "claim-window-sixteen/Handoff.lean",
 "Gap": "claim-window-sixteen/Gap.lean",
 "LiftBound": "claim-window-sixteen/LiftBound.lean",
 "Table16": "claim-window-sixteen/Table16.lean",
 "Reach16": "claim-window-sixteen/Reach16.lean",
 "FourScales": "claim-window-tilt/FourScales.lean",
 "ExponentSpace": "claim-window-tilt/ExponentSpace.lean",
 "BinaryLength": "claim-window-tilt/BinaryLength.lean",
 "TaggedWindows": "claim-window-tilt/TaggedWindows.lean",
 "BitWindows": "claim-window-tilt/BitWindows.lean",
 "InTheDigits": "claim-window-even-roots/InTheDigits.lean",
 "ExactSquare": "claim-window-even-roots/ExactSquare.lean",
 "PascalError": "claim-window-two-readings/PascalError.lean",
 "Curvature": "claim-window-two-readings/Curvature.lean",
 "TwoReadings": "claim-window-two-readings/TwoReadings.lean",
 "LinearClass": "claim-window-two-readings/LinearClass.lean",
 "Route": "claim-window-two-readings/Route.lean",
 "Scan": "claim-window-two-readings/Scan.lean",
 "BlockRing": "claim-window-odd-blocks/BlockRing.lean",
 "HarmonicPair": "claim-window-odd-blocks/HarmonicPair.lean",
 "Harmonic": "claim-window-odd-blocks/Harmonic.lean",
 "BlockProduct": "claim-window-odd-blocks/BlockProduct.lean",
 "Perturb": "claim-window-odd-blocks/Perturb.lean",
 "Meter": "claim-window-odd-blocks/Meter.lean",
 "Depth": "claim-window-odd-blocks/Depth.lean",
 "OldNumerator": "claim-window-odd-blocks/OldNumerator.lean",
 "Tighter": "claim-window-odd-blocks/Tighter.lean",
 "FindAll": "claim-window-two-readings/FindAll.lean",
 "BitBudget": "claim-window-even-roots/BitBudget.lean",
 "LargerRows": "claim-window-even-roots/LargerRows.lean",
 "Balanced": "claim-window-scale/Balanced.lean",
 "EveryOther": "claim-window-scale/EveryOther.lean",
 "JetParity": "claim-window-scale/JetParity.lean",
 "LastOdd": "claim-window-scale/LastOdd.lean",
 "TwoPart": "claim-window-scale/TwoPart.lean",
 "PairedFactors": "claim-window-scale/PairedFactors.lean",
 "NoDenominator": "claim-window-scale/NoDenominator.lean",
 "ExactScale": "claim-window-scale/ExactScale.lean",
 "GridPrice": "claim-window-scale/GridPrice.lean",
 "Consecutive": "claim-window-scale/Consecutive.lean",
 "CheckGrid": "claim-window-scale/CheckGrid.lean",
 "Content": "claim-window-scale/Content.lean",
 "Coordinates": "claim-window-address/Coordinates.lean",
 "Packing": "claim-window-address/Packing.lean",
 "DecodeRow": "claim-window-address/DecodeRow.lean",
 "OddAddress": "claim-window-address/OddAddress.lean",
 "Translated": "claim-window-address/Translated.lean",
 "Certified": "claim-window-address/Certified.lean",
 "Gate": "claim-window-address/Gate.lean",
 "Continue": "claim-window-address/Continue.lean",
 "LongLife": "claim-window-address/LongLife.lean",
 "ArbitraryTail": "claim-window-address/ArbitraryTail.lean",
 "Badges": "claim-window-address/Badges.lean",
 "PriceTables": "claim-window-address/PriceTables.lean",
 "SharpLimits": "claim-window-address/SharpLimits.lean",
 "LiftingRule": "claim-window-address/LiftingRule.lean",
 "CertifiedSlopes": "claim-window-address/CertifiedSlopes.lean",
 "KeepReading": "claim-window-address/KeepReading.lean",
 "Resolution": "claim-window-address/Resolution.lean",
 "ReadFurther": "claim-window-address/ReadFurther.lean",
 "Thresholds": "claim-window-address/Thresholds.lean",
 "MiddleTable": "claim-window-address/MiddleTable.lean",
 "Twin": "claim-window-address/Twin.lean",
 "Stairs": "claim-window-address/Stairs.lean",
 "Readings": "claim-window-address/Readings.lean",
 "RootWord": "claim-window-address/RootWord.lean",
 "PaidWords": "claim-window-address/PaidWords.lean",
 "FullReturn": "claim-window-address/FullReturn.lean",
 "Tangent": "claim-window-prime-band/Tangent.lean",
 "LiftOne": "claim-window-prime-band/LiftOne.lean",
 "FalseAlarms": "claim-window-shorter/FalseAlarms.lean",
 "SmallSteps": "claim-window-shorter/SmallSteps.lean",
 "LeadingDigits": "claim-window-shorter/LeadingDigits.lean",
 "OddCycle": "claim-window-growing/OddCycle.lean",
 "TwoIntervals": "claim-window-growing/TwoIntervals.lean",
 "MovingWindow": "claim-window-growing/MovingWindow.lean",
 "ExactOne": "claim-window-growing/ExactOne.lean",
 "CenterWindow": "claim-window-growing/CenterWindow.lean",
 "Fourth": "claim-window-growing/Fourth.lean",
 "LockedCenter": "claim-window-growing/LockedCenter.lean",
 "LowGuard": "claim-window-growing/LowGuard.lean",
 "SharedBudget": "claim-window-growing/SharedBudget.lean",
 "CompleteRate": "claim-window-growing/CompleteRate.lean",
 "Joint": "claim-window-growing/Joint.lean",
 "TwentyNine": "claim-window-growing/TwentyNine.lean",
 "RightTriangle": "claim-window-prime-band/RightTriangle.lean",
 "Rim": "claim-window-prime-band/Rim.lean",
 "Exceptions": "claim-window-prime-band/Exceptions.lean",
 "FiniteRim": "claim-window-prime-band/FiniteRim.lean",
 "FullCycle": "claim-window-prime-band/FullCycle.lean",
 "FirstBands": "claim-window-prime-band/FirstBands.lean",
 "Restored": "claim-window-prime-band/Restored.lean",
 "Sixteen": "claim-window-prime-band/Sixteen.lean",
 "ReadBoth": "claim-window-prime-band/ReadBoth.lean",
 "TwinColumns": "claim-window-prime-band/TwinColumns.lean",
 "Alphabet": "claim-window-address/Alphabet.lean",
 "List16": "claim-window-address/List16.lean",
 "List18": "claim-window-address/List18.lean",
 "List20": "claim-window-address/List20.lean",
 "FastDepth": "claim-window-address/FastDepth.lean",
 "Filter19": "claim-window-prime-band/Filter19.lean",
 "Escape": "claim-window-prime-band/Escape.lean",
 "ControlPath": "claim-window-prime-band/ControlPath.lean",
 "TheSameDraw": "claim-window-collision-limit/draw/TheSameDraw.lean"
}
MODULES=list(PRIOR)+"PairRecipe PairData PairIdentity TwentyNineGuard ReadingLimit Differentials OneNode ExactTie LastTie Homogeneous Residual ActualDomain FixedExponent RowCounts ThreePhases Outcomes EveryThreshold BatchGame DrawLimit PlaceTests PlayRounds Balance EvenRounds AskTheRow FixedAudit".split()


def need(ok,msg):
    if not ok:raise RuntimeError(msg)


def digest(p):
    with p.open("rb") as f:return hashlib.file_digest(f,"sha256").hexdigest()


def source(m):
    if m=="TheSameDraw":return ROOT/"draw"/"TheSameDraw.lean"
    if m in PRIOR:
        local=ROOT/"prior"/(m+".lean")
        return local if local.is_file() else ROOT.parent/PRIOR[m]
    return ROOT/(m+".lean")


def pins():
    return {m+".lean":digest(source(m)) for m in MODULES}


def verify(skip_export=False,controls=False):
    files=json.loads((ROOT/"pins.json").read_bytes())
    need(files==pins(),"Changed source bytes")
    print("Matched",len(files),"source files",flush=True)
    with tempfile.TemporaryDirectory(prefix="fixed-") as tmp:
        d=Path(tmp)
        shutil.copyfile(ROOT/"lean-toolchain",d/"lean-toolchain")
        env=dict(os.environ)
        env["LEAN_PATH"]=os.pathsep.join([tmp]+[str(Path(p).resolve()) for p in
                                          env.get("LEAN_PATH","").split(os.pathsep) if p])
        def run(*cmd, cap=1800):
            p=subprocess.run(cmd,env=env,cwd=d,timeout=cap,stdin=subprocess.DEVNULL,
                             stdout=subprocess.PIPE,stderr=subprocess.PIPE)
            out=p.stdout.decode("utf8")
            if p.returncode or p.stderr or "sorryAx" in out:
                raise RuntimeError(f"{cmd[:3]} {p.returncode}\n{out[-2400:]}\n{p.stderr[-1400:]}")
            return out
        version=run("lean","--version").strip()
        need("version 4.37.0-rc1," in version,"Use lean-toolchain")
        print(version,flush=True)
        audit={}
        for m in MODULES:
            file=m+".lean"
            shutil.copyfile(source(m),d/file)
            need(digest(d/file)==files[file],file)
            report=run("lean","-j1","-s65536","-DwarningAsError=true","-o",m+".olean",file)
            if m=="FixedAudit":
                for line in report.splitlines():
                    print(line,flush=True)
                    for name in NAMES:
                        if line == "'"+name+"' does not depend on any axioms":
                            audit[name]=[]
                        elif line.startswith("'"+name+"' depends on axioms: ["):
                            axioms=line.split("[",1)[1].split("]",1)[0].split(", ")
                            need(set(axioms)<=ALLOWED,name)
                            audit[name]=axioms
            else:
                print("Compiled",m,flush=True)
        need(set(audit)==set(NAMES),"Missing axiom report")
        result={"sources":files,"lean":version,"axioms":audit,"targets":NAMES}
        if controls:
            local=d/"tests"
            local.mkdir()
            subprocess.run(["bash",str(ROOT/"controls.sh")],env=dict(env,TESTDIR=str(local)),
                           cwd=local,timeout=300,check=True,stdin=subprocess.DEVNULL)
        if skip_export:return result
        proof=d/"fixed.ndjson"
        with proof.open("xb") as out:
            subprocess.run(["leanexport","FixedAudit","--",*NAMES],env=env,cwd=d,
                           stdout=out,check=True,timeout=900,stdin=subprocess.DEVNULL)
        before=digest(proof)
        print("Export",proof.stat().st_size,before,flush=True)
        first=run("leanchecker","--from-export",proof.name).strip()
        need("Lean default kernel accepts" in first,first)
        print(first,flush=True)
        second=run("lean4lean","-v","--import",proof.name).splitlines()
        loaded={s.split("adding thmDecl ",1)[1].split()[0] for s in second if "adding thmDecl " in s}
        need(set(NAMES)<=loaded and second[-1].startswith("checked "),"Second reader")
        need(before==digest(proof),"Export changed between replays")
        print(second[-1],flush=True)
        result.update(export=before,export_bytes=proof.stat().st_size,readers=[first,second[-1]])
        return result


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--compile-only",action="store_true",help="Skip both export checks")
    cli.add_argument("--save",type=Path,help="Write a new local replay record")
    cli.add_argument("--controls",action="store_true",help="Run the positive and negative examples with Bash")
    args=cli.parse_args()
    previous=ROOT/"replayed.json"
    old=json.loads(previous.read_bytes()) if previous.is_file() else None
    record=verify(args.compile_only,args.controls)
    if args.save:
        with args.save.open("x",encoding="utf-8") as out:
            json.dump(record,out,indent=2)
            out.write("\n")
    if old:
        need(all(old[k]==record[k] for k in ("sources","targets","axioms")),"Bundled record differs")
    if old and not args.compile_only:
        print("Same exported bytes as the bundled check:",old["export"]==record["export"])
    print("PASS",len(NAMES),"targets with",len(record.get("readers",[])),"export readers")
