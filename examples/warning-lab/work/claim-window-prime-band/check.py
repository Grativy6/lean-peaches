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
NAMES="""EarnedShelf.Learning.fact_iff_no_counterexample
EarnedShelf.Learning.retains
EarnedShelf.Learning.new_fact_iff
EarnedShelf.Learning.learns_iff_excludes
EarnedShelf.Learning.learns_about_iff
EarnedShelf.Learning.one_exclusion_iff
EarnedShelf.Learning.settled_has_no_single_exclusion
EarnedShelf.Learning.settled_iff_no_pair
EarnedShelf.Learning.all_pair_tests
EarnedShelf.Placement.last_shelf
EarnedShelf.Placement.excludes_rivals
EarnedShelf.Placement.partition_iff
EarnedShelf.Placement.gap
EarnedShelf.Placement.overlap
EarnedShelf.Placement.contradiction
EarnedShelf.Reading.actual_survives
EarnedShelf.Reading.read_more
EarnedShelf.Reading.hit_every_rival
EarnedShelf.Reading.budget_iff
EarnedShelf.Reading.whole_suffices_iff
EarnedShelf.Reading.unseen_neighbour
EarnedShelf.Reading.needs_all_iff
EarnedShelf.Reading.fixed_plan_iff
EarnedShelf.Majority.scan_correct
EarnedShelf.Majority.scan_calls
EarnedShelf.Majority.force_all
EarnedShelf.Majority.worst_case
EarnedShelf.Majority.budget_iff
EarnedShelf.Majority.majority_budget
EarnedShelf.Majority.split_count
EarnedShelf.Majority.certificate_iff
EarnedShelf.Majority.majority_certificate
EarnedShelf.Majority.earns_certificate
EarnedShelf.Scores.low_allowed
EarnedShelf.Scores.high_allowed
EarnedShelf.Scores.limits
EarnedShelf.Scores.above_iff
EarnedShelf.Scores.below_iff
EarnedShelf.Scores.two_completions_iff
EarnedShelf.Scores.edge_score
EarnedShelf.Scores.wins_iff
EarnedShelf.Majority.parity_iff
EarnedShelf.Majority.path_agreement
EarnedShelf.Majority.parity_every_book
EarnedShelf.Majority.any_yes_iff
EarnedShelf.Majority.any_no_certificate
EarnedShelf.Majority.any_yes_certificate
EarnedShelf.Majority.uniform_iff
EarnedShelf.Majority.uniform_three
EarnedShelf.Reading.each_page_has_a_rival
EarnedShelf.Reading.all_policies_iff
EarnedShelf.Reading.every_policy_independent_pages
EarnedShelf.Majority.first_no
EarnedShelf.Majority.same_next_query
EarnedShelf.Majority.last_positive
EarnedShelf.Gremlin.detect_iff
EarnedShelf.Gremlin.split_hit
EarnedShelf.Gremlin.false_edge
EarnedShelf.Gremlin.one_window
EarnedShelf.Gremlin.no_iff
EarnedShelf.Gremlin.yes_iff
EarnedShelf.Gremlin.no_lower
EarnedShelf.Gremlin.stops_length
EarnedShelf.Gremlin.stops_inside
EarnedShelf.Gremlin.x_blocks
EarnedShelf.Gremlin.best_no_iff
EarnedShelf.Gremlin.middle_x
LastStep.disagree
LastStep.learn_when_settled
LastStep.Two.start
LastStep.Two.last
LastStep.first_is_last_iff
LastStep.decides_iff
LastStep.other_bit
LastStep.no_spare_bit
LastStep.one_bit_exists
LastStep.letters
LastStep.one_word
LastStep.starts_late
LastStep.short
LastStep.quiet_prefix
LastStep.alter_prefix
LastStep.quiet_no
LastStep.must_eight
LastStep.later_prefix
LastStep.later_yes
LastStep.later_no
LastStep.tail_needed
LastStep.copy_read
LastStep.exact_plan
LastStep.seven_already
LastStep.endpoints
LastStep.in_tail
LastStep.no_repeat
LastStep.unskippable
LastStep.fixed_price
TinyNo.Evidence.last_support
TinyNo.Evidence.single_iff
TinyNo.Evidence.smallest_for_value
TinyNo.Evidence.minimal_iff
TinyNo.Evidence.factors_iff
TinyNo.Admission.retained_iff
TinyNo.Admission.admitted_iff
TinyNo.Admission.open_iff
TinyNo.Admission.remedy_iff
TinyNo.Choice.strict_flip
TinyNo.Choice.tie_to_a
TinyNo.Choice.strict_minimum
TinyNo.Choice.sharp_minima
TinyNo.Choice.fraction_bound
TinyNo.Choice.fraction_sharp
TinyNo.Choice.fine_only
TinyNo.Choice.tally
TinyNo.Choice.tiny_strict_change
TinyNo.Choice.stays_permitted
TinyNo.Choice.effect_iff
TinyNo.Choice.arbitrary_reach
TinyNo.Continuity.remember_iff
TinyNo.Continuity.zero_or_one
TinyNo.Continuity.active_iff
TinyNo.Continuity.changed_iff
TinyNo.Continuity.scoped_replay_iff
TinyNo.Continuity.whole_tree
TinyNo.Continuity.through_twelve
TinyNo.Delay.agree_zero
TinyNo.Delay.agree_step
TinyNo.Delay.split_needs_states
TinyNo.Delay.all_future_iff
TinyNo.Delay.witness_iff
TinyNo.Delay.finite_witness_iff
TinyNo.Delay.sharp
LastStep.same_event
LastStep.intact_or_silent
LastStep.minimal_finishes
LastStep.silence_iff
LastStep.pause
LastStep.second_correction
Window.PrimeBand.stair_end
Window.PrimeBand.stair_pos
Window.PrimeBand.stair_bound
Window.PrimeBand.stair_tight
Window.PrimeBand.right
Window.PrimeBand.diagonal
Window.PrimeBand.recurse
Window.PrimeBand.factorial_free
Window.PrimeBand.reduces
Window.PrimeBand.cycle_length
Window.PrimeBand.boundary
Window.PrimeBand.crest
Window.PrimeBand.band
Window.PrimeBand.scaled
Window.PrimeBand.discount
Window.PrimeBand.tail_residue
Window.PrimeBand.test
Window.PrimeBand.base_diff
Window.PrimeBand.term_size
Window.PrimeBand.never_zero
Window.PrimeBand.tile_cap
Window.PrimeBand.prime_cap
Window.PrimeBand.subtract_power
Window.PrimeBand.distinct
Window.PrimeBand.quick_return
Window.PrimeBand.short_accepts
Window.PrimeBand.reduce_exponent
Window.PrimeBand.full_test
Window.PrimeBand.all_except
Window.PrimeBand.large_prime
Window.PrimeBand.through_iff
Window.PrimeBand.resumed_iff
Window.PrimeBand.fit_bound
Window.PrimeBand.fit_rule
Window.PrimeBand.small_values
Window.PrimeBand.two_steps
Window.PrimeBand.three_steps
Window.PrimeBand.four_steps
Window.PrimeBand.rule19
Window.PrimeBand.direct_hit
Window.PrimeBand.repairs_iff
Window.PrimeBand.catalog
Window.PrimeBand.repairs1
Window.PrimeBand.repairs2
Window.PrimeBand.repairs3
Window.PrimeBand.repairs4
Window.PrimeBand.repairs5
Window.PrimeBand.repairs6
Window.PrimeBand.five_steps
Window.PrimeBand.new_29
Window.PrimeBand.input_agrees
Window.PrimeBand.row_agrees
Window.PrimeBand.slope_agrees
Window.PrimeBand.at_cons
Window.PrimeBand.tangent
Window.PrimeBand.shift_value
Window.PrimeBand.take_step
Window.PrimeBand.Responsive.move
Window.PrimeBand.Still.move
Window.PrimeBand.Still.constant
Window.PrimeBand.Responsive.refine
Window.PrimeBand.Responsive.separates
Window.PrimeBand.Responsive.choose
Window.PrimeBand.count_table
Window.PrimeBand.fit_table
Window.PrimeBand.count_eq
Window.PrimeBand.fit_eq
Window.PrimeBand.sign16
Window.PrimeBand.supplied
Window.PrimeBand.seen_hit
Window.PrimeBand.Same.symm
Window.PrimeBand.Same.join
Window.PrimeBand.Same.lower
Window.PrimeBand.Seen.lower
Window.PrimeBand.Seen.same
Window.PrimeBand.automatic
Window.PrimeBand.trim
Window.PrimeBand.switch_on
Window.PrimeBand.one_side
Window.PrimeBand.within
Window.PrimeBand.listed
Window.PrimeBand.checks19
Window.PrimeBand.checks17
Window.PrimeBand.exact19
Window.PrimeBand.cross17
Window.PrimeBand.at_one
Window.PrimeBand.at_nine
Window.PrimeBand.first_twin
Window.PrimeBand.advance_twin
Window.PrimeBand.Twin.lower
Window.PrimeBand.twin_unique
Window.PrimeBand.one_twin
Window.PrimeBand.twin_identity
Window.PrimeBand.same_seen
Window.PrimeBand.first_seen
Window.PrimeBand.exact_list
Window.PrimeBand.distinct_output
Window.PrimeBand.alive
Window.PrimeBand.stops
Window.PrimeBand.complete19
Window.PrimeBand.check_late
Window.PrimeBand.first_mod_of_same
Window.PrimeBand.period136
Window.PrimeBand.one_mod136
Window.PrimeBand.stationary
Window.PrimeBand.tie_price
Window.PrimeBand.early_control
Window.PrimeBand.seventeen_word
Window.PrimeBand.samples
Window.PrimeBand.floor_control
Window.PrimeBand.check_aloud
Window.PrimeBand.depth_control
Window.PrimeBand.end_control
Window.PrimeBand.no_late_72761
Window.PrimeBand.gremlin_iff
Window.PrimeBand.live
Window.PrimeBand.nineteen_settled
Window.PrimeBand.different
Window.PrimeBand.two_books
Window.PrimeBand.first_no_is_last
Window.PrimeBand.bit_exact
Window.PrimeBand.gremlin_enough
Window.PrimeBand.every_depth
Window.PrimeBand.step_record
Window.PrimeBand.stamp
Window.PrimeBand.stage1
Window.PrimeBand.stage2
Window.PrimeBand.stage3
Window.PrimeBand.nodoor
Window.PrimeBand.no_vacuous
Window.PrimeBand.still_two
Window.PrimeBand.progress_without_resolution
Window.PrimeBand.resolved_at_three
Window.PrimeBand.earned_no
Window.PrimeBand.spent_more
Window.PrimeBand.one_row_is_not_one_label""".split()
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
 "Alphabet": "claim-window-address/Alphabet.lean",
 "List16": "claim-window-address/List16.lean",
 "List18": "claim-window-address/List18.lean",
 "List20": "claim-window-address/List20.lean",
 "FastDepth": "claim-window-address/FastDepth.lean",
 "EarnedShelf": "the-last-no/EarnedShelf.lean",
 "LastStep": "the-last-no/LastStep.lean",
 "PageEight": "the-last-no/PageEight.lean",
 "FullTail": "the-last-no/FullTail.lean",
 "FixedPrice": "the-last-no/FixedPrice.lean",
 "TinyNo": "the-last-no/tiny/TinyNo.lean",
 "TinyAndLast": "the-last-no/TinyAndLast.lean",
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
 "TwentyNine": "claim-window-growing/TwentyNine.lean"
}
MODULES=list(PRIOR)+"RightTriangle Rim Exceptions FiniteRim FullCycle FirstBands Restored Tangent LiftOne Sixteen ReadBoth TwinColumns Filter19 Escape ControlPath LastRival LedgerBridge BandAudit".split()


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


def verify(skip_export=False):
    files=json.loads((ROOT/"pins.json").read_bytes())
    need(files==pins(),"Changed source bytes")
    print("Matched",len(files),"source files",flush=True)
    with tempfile.TemporaryDirectory(prefix="pair-") as tmp:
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
            if m=="BandAudit":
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
        if skip_export:return result
        proof=d/"pair.ndjson"
        with proof.open("xb") as out:
            subprocess.run(["leanexport","BandAudit","--",*NAMES],env=env,cwd=d,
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
    args=cli.parse_args()
    previous=ROOT/"replayed.json"
    old=json.loads(previous.read_bytes()) if previous.is_file() else None
    record=verify(args.compile_only)
    if args.save:
        with args.save.open("x",encoding="utf-8") as out:
            json.dump(record,out,indent=2)
            out.write("\n")
    if old:
        need(all(old[k]==record[k] for k in ("sources","targets","axioms")),"Bundled record differs")
    if old and not args.compile_only:
        print("Same exported bytes as the bundled check:",old["export"]==record["export"])
    print("PASS",len(NAMES),"targets with",len(record.get("readers",[])),"export readers")
