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
NAMES="""Window.Fold.Near.stable
Window.Fold.Near.return_step
Window.Fold.Near.improve
Window.Fold.Near.solves
Window.Fold.Near.exact
Window.Fold.Near.inv_stable
Window.Fold.expand
Window.Fold.stable_value
Window.Fold.stable_slope
Window.Fold.stable_rest
Window.Fold.adjustable
Window.Fold.coordinate
Window.Fold.warps
Window.Fold.Curve.stable
Window.Fold.Curve.slope_near
Window.Fold.Curve.center
Window.Fold.Curve.only_center
Window.Fold.Curve.consistent
Window.Fold.Curve.near
Window.Fold.Curve.linear
Window.Fold.Curve.square
Window.Fold.Curve.isometry
Window.Fold.Curve.covers
Window.Fold.Curve.image
Window.Nineteen.examples
Window.Nineteen.read_model
Window.Nineteen.model_size
Window.Nineteen.expansion
Window.Nineteen.at_five
Window.Nineteen.curve_digit
Window.Nineteen.scaled
Window.Nineteen.represent
Window.Nineteen.cycle
Window.Nineteen.table
Window.Nineteen.address
Window.Nineteen.lift_regular
Window.Nineteen.ordinary
Window.Nineteen.always_missing
Window.Nineteen.origin
Window.Nineteen.coarse
Window.Nineteen.unpack
Window.Nineteen.unscale
Window.Nineteen.read_in
Window.Nineteen.image
Window.Nineteen.narrowed
Window.Nineteen.special_iff
Window.Nineteen.exact_screen
Window.Nineteen.second
Window.Nineteen.turns
Window.Nineteen.return19
Window.Nineteen.cycle_exact
Window.Nineteen.cycle_left
Window.Nineteen.phase342
Window.Nineteen.phase18
Window.Nineteen.view_exact
Window.Nineteen.digit_ok
Window.Nineteen.digit_lt
Window.Nineteen.basic_digit
Window.Nineteen.first_square
Window.Nineteen.bright_square
Window.Nineteen.unit_square
Window.Nineteen.square_drop
Window.Nineteen.all_zero
Window.Nineteen.single
Window.Nineteen.item
Window.Nineteen.same_tally
Window.Nineteen.separate
Window.Nineteen.tile
Window.Nineteen.by_digit
Window.Nineteen.only_one
Window.Nineteen.one_tile
Window.Nineteen.set_count
Window.Nineteen.digit_nat
Window.Nineteen.lit
Window.Nineteen.base_counts
Window.Nineteen.peel
Window.Nineteen.sq_rec
Window.Nineteen.squares_exact
Window.Nineteen.line_ok
Window.Nineteen.as_square
Window.Nineteen.label_pos
Window.Nineteen.address_cast
Window.Nineteen.small_address
Window.Nineteen.address_rule
Window.Nineteen.square_at
Window.Nineteen.no_repeats
Window.Nineteen.all_addresses
Window.Nineteen.phase_count
Window.Nineteen.from_phase
Window.Nineteen.split
Window.Nineteen.period_exact
Window.Nineteen.repeats
Window.Nineteen.ordinary_count
Window.Nineteen.branch_count
Window.Nineteen.total
Window.Nineteen.exact_count
Window.Nineteen.floor_law
Window.Nineteen.unique_drop
Window.Nineteen.nonempty_cut
Window.Nineteen.earned19
Window.Nineteen.width_step
Window.Nineteen.pow_error
Window.Nineteen.linear_power
Window.Nineteen.period_step
Window.Nineteen.leap
Window.Nineteen.start_unit
Window.Nineteen.movement
Window.Nineteen.first_new_digit
Window.Nineteen.forward
Window.Nineteen.target_motion
Window.Nineteen.adjacent_digit
Window.Nineteen.narrow_center
Window.Nineteen.chosen
Window.Nineteen.at_spine
Window.Nineteen.compatible
Window.Nineteen.Initial.front
Window.Nineteen.Initial.drop
Window.Nineteen.first_only
Window.Nineteen.centered
Window.Nineteen.exponent_square
Window.Nineteen.period_size
Window.Nineteen.positive
Window.Nineteen.phase_period
Window.Nineteen.corner_lower
Window.Nineteen.corner_small
Window.Nineteen.corner_mod
Window.Nineteen.pass_corner
Window.Nineteen.pass_same
Window.Nineteen.pass_down
Window.Nineteen.twice_dvd
Window.Nineteen.settled_square
Window.Nineteen.leaves
Window.Nineteen.settled
Window.Nineteen.last_digit
Window.Nineteen.next_small
Window.Nineteen.next_place
Window.Nineteen.phase_step
Window.Nineteen.next_corner
Window.Nineteen.one_step
Window.Nineteen.options_table
Window.Nineteen.children
Window.Nineteen.probes241
Window.Nineteen.deriv_value
Window.Nineteen.deriv_cost
Window.Nineteen.rate_value
Window.Nineteen.rate_cost
Window.Nineteen.identity
Window.Nineteen.stable_Q
Window.Nineteen.slope_Q
Window.Nineteen.five_checks
Window.Nineteen.no_zero
Window.Nineteen.signal_ne
Window.Nineteen.pivot_zero
Window.Nineteen.center_zero
Window.Nineteen.never_stays
Window.Nineteen.anchor
Window.Nineteen.Q_shift
Window.Nineteen.strip_nine
Window.Nineteen.normalized
Window.Nineteen.signals
Window.Nineteen.nine_times
Window.Nineteen.at_phase
Window.Nineteen.zero_at_five
Window.Nineteen.close_five
Window.Nineteen.low_factor
Window.Nineteen.two_factors
Window.Nineteen.full_special
Window.Nineteen.every_depth
Window.Nineteen.strip_ok
Window.Nineteen.parts
Window.Nineteen.value_test
Window.Nineteen.accepts_iff
Window.Nineteen.reading
Window.Nineteen.all_digits
Window.Nineteen.first_miss
Window.Nineteen.must_pass
Window.Nineteen.away
Window.Nineteen.child_under
Window.Nineteen.fail_child
Window.Nineteen.new_hit
Window.Nineteen.next_period
Window.Nineteen.child_unique
Window.Nineteen.permanent_child
Window.Nineteen.permanent_descendant
Window.Nineteen.only_corner
Window.Nineteen.unique_open
Window.Nineteen.due_pos
Window.Nineteen.next_due
Window.Nineteen.first_iff
Window.Nineteen.slot_ok
Window.Nineteen.final_iff
Window.Nineteen.one_pass
Window.Nineteen.rotate
Window.Nineteen.extra_bound
Window.Nineteen.block
Window.Nineteen.join
Window.Nineteen.loss_le
Window.Nineteen.loss_mono
Window.Nineteen.window
Window.Nineteen.starting_here
Window.Nineteen.attained
Window.Nineteen.piece
Window.Nineteen.Budget.add
Window.Nineteen.Budget.remove
Window.Nineteen.Budget.more
Window.Nineteen.many
Window.Nineteen.short
Window.Nineteen.nearest
Window.Nineteen.logarithmic
Window.Nineteen.rough
Window.Nineteen.relative
Window.Nineteen.density
Window.Nineteen.read_head
Window.Nineteen.light_iff
Window.Nineteen.square_same
Window.Nineteen.check_iff
Window.Nineteen.first_stop
Window.Nineteen.verifies_corner
Window.Nineteen.forty_two
Window.Nineteen.initial_part
Window.Nineteen.read_next
Window.Nineteen.marks
Window.Nineteen.three_returns
Window.Nineteen.missed
Window.Nineteen.permanent
Window.Nineteen.contrast
Window.Nineteen.once_around
Window.Nineteen.reads_1031
Window.Nineteen.two_tests
Window.Nineteen.Route.close
Window.Nineteen.Route.expand_local
Window.Nineteen.Route.solve_local
Window.Nineteen.Route.row_cast
Window.Nineteen.Route.row_small
Window.Nineteen.Route.row_eq
Window.Nineteen.Route.local_words
Window.Nineteen.starts
Window.Nineteen.one_more
Window.Nineteen.Route.down
Window.Nineteen.Route.initial
Window.Nineteen.different
Window.Nineteen.Route.live
Window.Nineteen.thirty_eight
Window.Nineteen.Route.notebook
Window.Nineteen.Notebook.row_options
Window.Nineteen.Notebook.first_entry
Window.Nineteen.Notebook.determined
Window.Nineteen.exactly_two
Window.Nineteen.starts_apart
Window.Nineteen.no_fixed_row
Window.Nineteen.cannot_represent""".split()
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
 "PairRecipe": "claim-window-collision-limit/PairRecipe.lean"
}
MODULES=list(PRIOR)+"StepUnit CurveChange SquareChart Bend19 FirstDigit19 Address19 Order19 SquareDigit CountTiles SquareCount SpecialCensus Count19 ShiftTarget Motion FirstChange Corner19 Extensions ObstructionData Identity19 Nonzero19 SignalShift SquareSignal Stop19 OnlyCorner Blocks19 Windows19 Frequency19 Screen19 Bench19 Blind19 TwoRoutes OneMore19 Histories19 ScreenAudit".split()


def need(ok,msg):
    if not ok:raise RuntimeError(msg)


def digest(p):
    with p.open("rb") as f:return hashlib.file_digest(f,"sha256").hexdigest()


def source(m):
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
    with tempfile.TemporaryDirectory(prefix="nineteen-") as tmp:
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
            if m=="ScreenAudit":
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
        proof=d/"nineteen.ndjson"
        with proof.open("xb") as out:
            subprocess.run(["leanexport","ScreenAudit","--",*NAMES],env=env,cwd=d,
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
