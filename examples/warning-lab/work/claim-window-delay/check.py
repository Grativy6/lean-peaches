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
NAMES="""Window.Delay.remove_odd
Window.Delay.constant_odd
Window.Delay.peel
Window.Delay.ladder_form
Window.Delay.ladder_divides
Window.Delay.ladder_step
Window.Delay.propagate
Window.Delay.finite_test
Window.Delay.local_test
Window.Delay.scale
Window.Delay.trade
Window.Delay.headroom
Window.Delay.disk_value
Window.Delay.disk_start
Window.Delay.translate
Window.Delay.twice_start
Window.Delay.equal_depth
Window.Delay.enough
Window.Delay.ceiling
Window.Delay.mixed_iff
Window.Delay.none_iff
Window.Delay.some_iff
Window.Delay.first_le
Window.Delay.same_first
Window.Delay.price_one
Window.Delay.positive_iff
Window.Delay.delay_eq
Window.Delay.immediate
Window.Delay.descending
Window.Delay.at_most
Window.Delay.charges
Window.Delay.price
Window.Delay.budget
Window.Delay.cost_positive
Window.Delay.at_least
Window.Delay.one_block
Window.Delay.no_hidden
Window.Delay.hidden_bound
Window.Delay.plus_at
Window.Delay.times_at
Window.Delay.Represents.plus
Window.Delay.Represents.times
Window.Delay.Represents.next
Window.Delay.Represents.linear
Window.Delay.unit_tape
Window.Delay.build_ok
Window.Delay.tape_ok
Window.Delay.divisor_rule
Window.Delay.content
Window.Delay.right_height
Window.Delay.last_test
Window.Delay.last_correct
Window.Delay.measure_ok
Window.Delay.disk_nonzero
Window.Delay.weight_eq
Window.Delay.parent_pos
Window.Delay.branches_iff
Window.Delay.branch_order
Window.Delay.varying_kept
Window.Delay.charge_kept
Window.Delay.length_bound
Window.Delay.delay_subsidy
Window.Delay.winning_change
Window.Delay.not_hidden
Window.Delay.allocation
Window.Delay.band_iff
Window.Delay.band_keeps
Window.Delay.band_order
Window.Delay.band_number
Window.Delay.prepare_ends
Window.Delay.advance
Window.Delay.plan_range
Window.Delay.covers
Window.Delay.order
Window.Delay.total
Window.Delay.small_view
Window.Delay.tick_multiple
Window.Delay.clock_reading
Window.Delay.high_power
Window.Delay.impossible
Window.Delay.safe
Window.Delay.preserved
Window.Delay.ask_range
Window.Delay.exact_flags
Window.Delay.ask_price
Window.Delay.ordered
Window.Delay.reader_ordered
Window.Delay.inspect_iff
Window.Delay.all_with_flags
Window.Delay.all_factors
Window.Delay.sound_factors
Window.Delay.covered
Window.Delay.by_factors
Window.Delay.six_checked
Window.Delay.full_checked
Window.Delay.tally
Window.Delay.done
Window.Delay.count_free
Window.Delay.at_thirty_eight
Window.Delay.direct_38
Window.Delay.three_work
Window.Delay.pair_iff
Window.Delay.modulus_one
Window.Delay.shared_meter
Window.Delay.no_two
Window.Delay.three_minimum
Window.Delay.exact_minimum
Window.Delay.layer0
Window.Delay.layer1
Window.Delay.layer2
Window.Delay.layer3
Window.Delay.layer4
Window.Delay.layer5
Window.Delay.layer6
Window.Delay.layer7
Window.Delay.layer8
Window.Delay.layer9
Window.Delay.layer10
Window.Delay.layer11
Window.Delay.layer12
Window.Delay.layer13
Window.Delay.layer14
Window.Delay.layer15
Window.Delay.layer16
Window.Delay.layer17
Window.Delay.layer18
Window.Delay.layer19
Window.Delay.layer20
Window.Delay.layer21
Window.Delay.layer22
Window.Delay.layer23
Window.Delay.layer24
Window.Delay.layer25
Window.Delay.layer26
Window.Delay.layer27
Window.Delay.layer28
Window.Delay.layer29
Window.Delay.layer30
Window.Delay.layer31
Window.Delay.layer32
Window.Delay.flattened
Window.Delay.to_twenty_one
Window.Delay.none_needed
Window.Delay.no_read
Window.Delay.via_tree
Window.Delay.optimal_for_plan
Window.Delay.menu_ok
Window.Delay.unique_tick
Window.Delay.in_menu
Window.Delay.useful
Window.Delay.move_pair
Window.Delay.transfer
Window.Delay.small_menu
Window.Delay.forced
Window.Delay.all_minimizers
Window.Delay.replacements
Window.Delay.three_rows
Window.Delay.two_miss
Window.Delay.need_three
Window.Delay.identification_price
Window.Delay.decreasing
Window.Delay.signed_model
Window.Delay.sign_unit
Window.Delay.unified
Window.Delay.conservation
Window.Delay.level_balance
Window.Delay.single_drop
Window.Delay.refine_after
Window.Delay.descend_many
Window.Delay.permanent
Window.Delay.local_ceiling
Window.Delay.both_children
Window.Delay.root_payment
Window.Delay.root_ceiling
Window.Delay.late
Window.Delay.simultaneous
Window.Delay.trapped
Window.Delay.trap_next
Window.Delay.rescued
Window.Delay.early_tie
Window.Delay.empty_pair
Window.Delay.silent
Window.Delay.permanent_46
Window.Delay.late_46
Window.Delay.factors17
Window.Delay.original_count""".split()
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
    "OddMultiple": "claim-window-thirteen/OddMultiple.lean",
    "OddRows": "claim-window-thirteen/OddRows.lean",
    "Pulse": "claim-window-sixteen/Pulse.lean",
    "Column": "claim-window-sixteen/Column.lean",
    "Period": "claim-window-sixteen/Period.lean",
    "Inverse": "claim-window-sixteen/Inverse.lean",
    "Resume": "claim-window-sixteen/Resume.lean",
    "Handoff": "claim-window-sixteen/Handoff.lean",
    "Gap": "claim-window-sixteen/Gap.lean",
    "PascalError": "claim-window-two-readings/PascalError.lean",
    "Curvature": "claim-window-two-readings/Curvature.lean",
    "TwoReadings": "claim-window-two-readings/TwoReadings.lean",
    "LinearClass": "claim-window-two-readings/LinearClass.lean",
    "Route": "claim-window-two-readings/Route.lean",
    "Stable": "claim-window-two-readings/Stable.lean",
    "BlockRing": "claim-window-odd-blocks/BlockRing.lean",
    "HarmonicPair": "claim-window-odd-blocks/HarmonicPair.lean",
    "Harmonic": "claim-window-odd-blocks/Harmonic.lean",
    "BlockProduct": "claim-window-odd-blocks/BlockProduct.lean",
    "Perturb": "claim-window-odd-blocks/Perturb.lean",
    "Meter": "claim-window-odd-blocks/Meter.lean",
    "Depth": "claim-window-odd-blocks/Depth.lean",
    "FullBranch": "claim-window-two-readings/FullBranch.lean",
    "Continue": "claim-window-two-readings/Continue.lean",
    "Branches": "claim-window-binary/Branches.lean",
    "Binomial": "claim-window-binary/Binomial.lean",
    "LiftBound": "claim-window-sixteen/LiftBound.lean",
    "Advance": "claim-window-sixteen/Advance.lean",
    "AnyLimit": "claim-window-binary/AnyLimit.lean",
    "AnyJump": "claim-window-binary/AnyJump.lean",
    "Interpolation": "claim-window-cover/Interpolation.lean",
    "Endings": "claim-window-cover/Endings.lean",
    "CoverBound": "claim-window-cover/CoverBound.lean",
    "Slice": "claim-window-cover/Slice.lean",
    "FullDepth": "claim-window-cover/FullDepth.lean",
    "DeepCount": "claim-window-cover/DeepCount.lean",
    "ZeroPlaces": "claim-window-cover/ZeroPlaces.lean",
    "Prices": "claim-window-cover/Prices.lean",
    "Census": "claim-window-stable/Census.lean",
    "Permanent": "claim-window-stable/Permanent.lean",
    "Plateau": "claim-window-stable/Plateau.lean",
    "AtLength": "claim-window-stable/AtLength.lean",
    "Price": "claim-window-stable/Price.lean",
    "ForkFlow": "claim-window-stable/ForkFlow.lean",
    "OldNumerator": "claim-window-odd-blocks/OldNumerator.lean",
    "Unknown": "claim-window-settling/Unknown.lean",
    "Lower": "claim-window-settling/Lower.lean",
    "Dichotomy": "claim-window-settling/Dichotomy.lean",
    "Cleared": "claim-window-settling/Cleared.lean",
    "FourCoefficients": "claim-window-crossover/prior/FourCoefficients.lean",
    "Prefix": "claim-window-crossover/prior/Prefix.lean",
    "CertifiedDigits": "claim-window-crossover/prior/CertifiedDigits.lean",
    "Degree": "claim-window-crossover/prior/Degree.lean",
    "Split": "claim-window-crossover/prior/Split.lean",
    "DiskCapacity": "claim-window-crossover/prior/DiskCapacity.lean",
    "Propagation": "claim-window-crossover/prior/Propagation.lean",
    "StripeCongruence": "claim-window-crossover/prior/StripeCongruence.lean",
    "OrderTwo": "room-a-stripes/OrderTwo.lean",
    "BitChange": "room-a-stripes/BitChange.lean",
    "SpecialPole": "room-a-stripes/SpecialPole.lean",
    "RegularShift": "room-a-stripes/RegularShift.lean",
    "BitLift": "room-a-stripes/BitLift.lean",
    "Prescribe": "room-a-stripes/Prescribe.lean",
    "Borrow": "room-a-stripes/Borrow.lean",
    "FixedOrders": "room-a-stripes/FixedOrders.lean",
    "FourMissing": "claim-window-crossover/prior/FourMissing.lean",
    "StripeInterpolation": "claim-window-crossover/prior/StripeInterpolation.lean",
    "RegularValue": "room-a-stripes/RegularValue.lean",
    "PreservedBits": "room-a-stripes/PreservedBits.lean",
    "CentralDifference": "room-a-stripes/CentralDifference.lean",
    "FarGrowth": "room-a-stripes/FarGrowth.lean",
    "BinomialRoom": "room-a-stripes/BinomialRoom.lean",
    "QuadraticOrder": "room-a-stripes/QuadraticOrder.lean",
    "StripeRule": "claim-window-crossover/prior/StripeRule.lean",
    "ExactSplit": "room-a-stripes/ExactSplit.lean",
    "DiskPencil": "room-a-stripes/DiskPencil.lean",
    "ClearQuadratic": "room-a-stripes/ClearQuadratic.lean",
    "OutsideProduct": "room-a-stripes/OutsideProduct.lean",
    "Paired": "room-a-stripes/Paired.lean",
    "ForcedPair": "room-a-stripes/ForcedPair.lean",
    "Differences": "claim-window-ladders/Differences.lean",
    "FlatRows": "claim-window-narrow/FlatRows.lean",
    "WeightedBound": "claim-window-narrow/WeightedBound.lean",
    "Mixed": "claim-window-narrow/Mixed.lean",
    "Probe": "claim-window-narrow/Probe.lean",
    "Frontier": "claim-window-narrow/Frontier.lean",
    "Cache": "claim-window-narrow/Cache.lean",
    "Reader": "claim-window-narrow/Reader.lean",
    "Ledger": "claim-window-narrow/Ledger.lean",
    "LastDigits": "claim-window-ladders/LastDigits.lean",
    "ShortBands": "claim-window-ladders/ShortBands.lean",
    "Tighter": "claim-window-odd-blocks/Tighter.lean",
    "Savings": "claim-window-odd-blocks/Savings.lean",
    "FourTimes": "claim-window-odd-blocks/FourTimes.lean",
    "LcmBand": "claim-window-odd-blocks/LcmBand.lean",
    "OddFrontier": "claim-window-odd-blocks/OddFrontier.lean",
    "PriceTag": "claim-window-narrow/PriceTag.lean",
    "Heights": "claim-window-finite/Heights.lean",
    "Reduction": "claim-window-finite/Reduction.lean",
    "Critical": "claim-window-settling/Critical.lean",
    "Centre": "claim-window-settling/Centre.lean",
    "SharpLine": "claim-window-settling/SharpLine.lean",
    "Equivalence": "claim-window-settling/Equivalence.lean",
    "Readout": "claim-window-settling/Readout.lean",
    "Accumulation": "claim-window-finite/Accumulation.lean",
    "Minimal": "claim-window-finite/Minimal.lean",
    "TaylorPoint": "claim-window-finite/TaylorPoint.lean",
    "Wronskian": "claim-window-finite/Wronskian.lean",
    "BoxCollision": "claim-window-finite/BoxCollision.lean",
    "Auxiliary": "claim-window-finite/Auxiliary.lean",
    "Bill": "claim-window-finite/Bill.lean",
    "Coefficients": "claim-window-slots/Coefficients.lean",
    "SmallRows": "claim-window-slots/SmallRows.lean",
    "AtDepth": "claim-window-slots/AtDepth.lean",
    "DifferenceCode": "claim-window-slots/DifferenceCode.lean",
    "SmallCertificate": "claim-window-slots/SmallCertificate.lean",
    "ForcedPrime": "claim-window-slots/ForcedPrime.lean",
    "Nonvanishing": "claim-window-finite/Nonvanishing.lean",
    "Multiplicity": "claim-window-slots/Multiplicity.lean",
    "RowZeros": "claim-window-slots/RowZeros.lean",
    "UnconditionalRoots": "claim-window-slots/UnconditionalRoots.lean",
    "JumpSize": "claim-window-two-readings/JumpSize.lean",
    "Double": "claim-window-two-readings/Double.lean",
    "Climb": "claim-window-two-readings/Climb.lean",
    "Seed": "claim-window-ladders/Seed.lean",
    "Extract": "claim-window-ladders/Extract.lean",
    "Collection": "claim-window-ladders/Collection.lean",
    "BranchRoots": "claim-window-slots/BranchRoots.lean",
    "Divisibility": "claim-window-finite/Divisibility.lean",
    "Neighbours": "claim-window-finite/Neighbours.lean",
    "TwoScales": "claim-window-slots/TwoScales.lean",
    "SameEnding": "claim-window-slots/SameEnding.lean",
    "CountingSlots": "claim-window-slots/CountingSlots.lean",
    "LongSuffix": "claim-window-slots/LongSuffix.lean",
    "UniformScale": "claim-window-slots/UniformScale.lean",
    "FixedPair": "claim-window-slots/FixedPair.lean",
    "ShortWitness": "claim-window-slots/ShortWitness.lean",
    "WideRatio": "claim-window-slots/WideRatio.lean",
    "AllAllowances": "claim-window-slots/AllAllowances.lean",
    "Single": "claim-window-slots/Single.lean",
    "Taper": "claim-window-roots/Taper.lean",
    "Weighted": "claim-window-roots/Weighted.lean",
    "NewPairs": "claim-window-roots/NewPairs.lean",
    "SmallerBills": "claim-window-roots/SmallerBills.lean",
    "Arrival": "claim-window-roots/Arrival.lean",
    "LinearStep": "claim-window-roots/LinearStep.lean",
    "QuadraticTest": "claim-window-roots/QuadraticTest.lean",
    "MissingPair": "claim-window-roots/MissingPair.lean",
    "Exceptional": "claim-window-settling/Exceptional.lean",
    "Decision": "claim-window-roots/Decision.lean",
    "Ending": "claim-window-ladders/Ending.lean",
    "Atlas": "claim-window-ladders/Atlas.lean",
    "Cells": "claim-window-roots/Cells.lean",
    "CountBoth": "claim-window-roots/CountBoth.lean",
    "Certified": "claim-window-roots/Certified.lean",
    "Reassigned": "claim-window-roots/Reassigned.lean"
}
MODULES=list(PRIOR)+"Peel LadderTest Preserve DiskTest FirstChange Budget Tape TapeDegree BranchesByDegree FirstHit Blueprint Clocks ShortList ByFactors Seventeen ThreeClocks Layers17 End17 Identification ThreeRows Shrink NeverBack HitTransfer DelayExamples DelayAudit".split()


def need(ok,msg):
    if not ok:raise RuntimeError(msg)


def digest(p):
    with p.open("rb") as f:return hashlib.file_digest(f,"sha256").hexdigest()


def source(m):
    if m in PRIOR:
        local=ROOT/"prior"/(m+".lean")
        return local if local.is_file() else ROOT.parent/PRIOR[m]
    return ROOT/(m+".lean")


PAIR_NAMES="""Window.Delay.step_iff
Window.Delay.twin_view
Window.Delay.unit_period
Window.Delay.simultaneous_step
Window.Delay.same_conflicts
Window.Delay.beside
Window.Delay.near_test
Window.Delay.marker_needed
Window.Delay.interchangeable
Window.Delay.halfway_safe
Window.Delay.next_size
Window.Delay.next_miss
Window.Delay.paired_half
Window.Delay.odd_pair
Window.Delay.same_record
Window.Delay.no_conflict
Window.Delay.no_reader
Window.Delay.last_bit""".split()


def closure(module):
    result=[]
    def visit(m):
        if m in result:return
        for line in source(m).read_text(encoding="utf-8").splitlines():
            if line.startswith("import "):
                for dep in line.split()[1:]:
                    if not dep.startswith(("Mathlib","Lean","Std")):visit(dep)
        result.append(m)
    visit(module)
    return result


def pins(modules=MODULES):
    return {m+".lean":digest(source(m)) for m in modules}


def verify(skip_export=False,neighbours=False):
    root="PairAudit" if neighbours else "DelayAudit"
    names=PAIR_NAMES if neighbours else NAMES
    modules=closure(root) if neighbours else MODULES
    pinfile="pair-pins.json" if neighbours else "pins.json"
    files=json.loads((ROOT/pinfile).read_bytes())
    need(files==pins(modules),"Changed source bytes")
    print("Matched",len(files),"source files",flush=True)
    with tempfile.TemporaryDirectory(prefix="delay-") as tmp:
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
        for m in modules:
            file=m+".lean"
            shutil.copyfile(source(m),d/file)
            need(digest(d/file)==files[file],file)
            report=run("lean","-j1","-DwarningAsError=true","-o",m+".olean",file)
            if m==root:
                for line in report.splitlines():
                    print(line,flush=True)
                    for name in names:
                        if line == "'"+name+"' does not depend on any axioms":
                            audit[name]=[]
                        elif line.startswith("'"+name+"' depends on axioms: ["):
                            axioms=line.split("[",1)[1].split("]",1)[0].split(", ")
                            need(set(axioms)<=ALLOWED,name)
                            audit[name]=axioms
            else:
                print("Compiled",m,flush=True)
        need(set(audit)==set(names),"Missing axiom report")
        result={"sources":files,"lean":version,"axioms":audit,"targets":names}
        if skip_export:return result
        proof=d/"delay.ndjson"
        with proof.open("xb") as out:
            subprocess.run(["leanexport",root,"--",*names],env=env,cwd=d,
                           stdout=out,check=True,timeout=900,stdin=subprocess.DEVNULL)
        before=digest(proof)
        print("Export",proof.stat().st_size,before,flush=True)
        first=run("leanchecker","--from-export",proof.name).strip()
        need("Lean default kernel accepts" in first,first)
        print(first,flush=True)
        second=run("lean4lean","-v","--import",proof.name).splitlines()
        loaded={s.split("adding thmDecl ",1)[1].split()[0] for s in second if "adding thmDecl " in s}
        need(set(names)<=loaded and second[-1].startswith("checked "),"Second reader")
        need(before==digest(proof),"Export changed between replays")
        print(second[-1],flush=True)
        result.update(export=before,export_bytes=proof.stat().st_size,readers=[first,second[-1]])
        return result


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--compile-only",action="store_true",help="Skip both export checks")
    cli.add_argument("--save",type=Path,help="Write a new local replay record")
    cli.add_argument("--neighbours",action="store_true",help="Check adjacent rows instead of the main study")
    args=cli.parse_args()
    previous=ROOT/("pair-replay.json" if args.neighbours else "replayed.json")
    old=json.loads(previous.read_bytes()) if previous.is_file() else None
    record=verify(args.compile_only,args.neighbours)
    if args.save:
        with args.save.open("x",encoding="utf-8") as out:
            json.dump(record,out,indent=2)
            out.write("\n")
    if old:
        need(all(old[k]==record[k] for k in ("sources","targets","axioms")),"Bundled record differs")
    if old and not args.compile_only:
        print("Same exported bytes as the bundled check:",old["export"]==record["export"])
    print("PASS",len(record['targets']),"targets with",len(record.get("readers",[])),"export readers")
