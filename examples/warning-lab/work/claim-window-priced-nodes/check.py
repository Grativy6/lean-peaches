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
CORE_NAMES="""Window.Addresses.Exact.mul
Window.Addresses.Exact.iff_dvd
Window.Addresses.Exact.nonzero
Window.Addresses.pair_exact
Window.Addresses.rent_exact
Window.Addresses.pair_iff
Window.Addresses.common_symm
Window.Addresses.radius_iff
Window.Addresses.reach
Window.Addresses.reaches
Window.Addresses.no_shared
Window.Addresses.variable_cover
Window.Addresses.free_cover
Window.Addresses.roots_monic
Window.Addresses.roots_degree
Window.Addresses.vanishes
Window.Addresses.product_at
Window.Addresses.remove_one
Window.Addresses.adjustment_low
Window.Addresses.formula
Window.Addresses.Room.enough
Window.Addresses.Room.member
Window.Addresses.neighbor_pay
Window.Addresses.pays_denominator
Window.Addresses.pays_factor
Window.Addresses.Room.recover
Window.Addresses.low_iff
Window.Addresses.Inside.subset
Window.Addresses.factor_odd
Window.Addresses.Inside.unit
Window.Addresses.Inside.div
Window.Addresses.product_diff
Window.Addresses.paid_diff
Window.Addresses.core_diff
Window.Addresses.Inside.step
Window.Addresses.cost_term
Window.Addresses.correction
Window.Addresses.paid_slope
Window.Addresses.inside
Window.Addresses.same_precision
Window.Addresses.mod_two
Window.Addresses.both_odd
Window.Addresses.digit_choice
Window.Addresses.Record.precision
Window.Addresses.Record.step
Window.Addresses.Record.walk_ok
Window.Addresses.Record.address_ok
Window.Addresses.Record.within
Window.Addresses.Record.owns
Window.Addresses.Record.only
Window.Addresses.Record.complete
Window.Addresses.Record.stable
Window.Addresses.Record.existing
Window.Addresses.shifted_shape
Window.Addresses.shifted_other
Window.Addresses.shifted_center
Window.Addresses.shifted_empty
Window.Addresses.exact_budget
Window.Addresses.in_cell
Window.Addresses.cylinder_size
Window.Addresses.is_match
Window.Addresses.sum_cells
Window.Addresses.Record.tiles
Window.Addresses.Record.distinct
Window.Addresses.Record.size
Window.Addresses.to_top
Window.Addresses.top_room
Window.Addresses.overlap
Window.Addresses.double_booked
Window.Addresses.strictly_fewer
Window.Addresses.Record.center
Window.Addresses.Record.whole
Window.Addresses.Record.before
Window.Addresses.Record.first
Window.Addresses.local_of_common
Window.Addresses.shiftedCount_monic
Window.Addresses.factorial_cancel
Window.Addresses.pass_iff
Window.Addresses.state_match
Window.Addresses.Meter.present
Window.Addresses.Meter.valid
Window.Addresses.Meter.exact_start
Window.Addresses.Meter.before
Window.Addresses.Meter.eventual
Window.Addresses.Record.floor
Window.Addresses.inside_product
Window.Addresses.outside_product
Window.Addresses.Record.beyond
Window.Addresses.Record.base_product
Window.Addresses.move_safe
Window.Addresses.scaled_all
Window.Addresses.Meter.product
Window.Addresses.genuine
Window.Addresses.Model.level
Window.Addresses.product_cast
Window.Addresses.change_recovers
Window.Addresses.change_pass
Window.Addresses.altered_ok
Window.Addresses.Meter.normal
Window.Addresses.Meter.exact
Window.Addresses.Meter.full_cell
Window.Addresses.moved_exact
Window.Addresses.movement
Window.Addresses.other_node
Window.Addresses.lift_change
Window.Addresses.counts_price
Window.Addresses.Meter.count_bits
Window.Addresses.lower
Window.Addresses.upper
Window.Addresses.free_radius
Window.Addresses.free_active
Window.Addresses.aligned
Window.Addresses.have_one
Window.Addresses.centered
Window.Addresses.from_column
Window.Addresses.active_free
Window.Addresses.blank_low
Window.Addresses.blank_top
Window.Addresses.half_height
Window.Addresses.count_blank
Window.Addresses.live_count
Window.Addresses.free_count
Window.Addresses.short_numbers
Window.Addresses.short_footing
Window.Addresses.short_complete
Window.Addresses.blanks_le
Window.Addresses.blanks_power
Window.Addresses.all_free_iff
Window.Addresses.rebuild_low
Window.Addresses.wide_size
Window.Addresses.wide_radius
Window.Addresses.wide_cost
Window.Addresses.wide_tests
Window.Addresses.wide_meter
Window.Addresses.zero_iff_power
Window.Addresses.free137
Window.Addresses.free137_other
Window.Addresses.neighbor_term
Window.Addresses.Record.touch
Window.Addresses.Record.touch_iff
Window.Addresses.Record.touch_union
Window.Addresses.radius_mono
Window.Addresses.Record.in_subcell
Window.Addresses.Record.sub_disjoint
Window.Addresses.Record.together
Window.Addresses.Record.pair_price
Window.Addresses.meter_pair
Window.Addresses.short_start
Window.Addresses.future_count
Window.Addresses.future_zero
Window.Addresses.small_before
Window.Addresses.last_pair
Window.Addresses.rest_paid
Window.Addresses.twelve_count
Window.Addresses.sum_price
Window.Addresses.uniform_price
Window.Addresses.exact_351
Window.Addresses.exact_flat
Window.Addresses.exact_plan
Window.Addresses.missed_slot
Window.Addresses.Sheet.meter
Window.Addresses.Sheet.answer
Window.Addresses.Sheet.price
Window.Addresses.sheet3
Window.Addresses.public3
Window.Addresses.sheet16
Window.Addresses.public16
Window.Addresses.sheet17
Window.Addresses.public17
Window.Addresses.sheet18
Window.Addresses.public18
Window.Addresses.sheet20
Window.Addresses.public20
Window.Addresses.sheet22
Window.Addresses.public22
Window.Addresses.sheet42
Window.Addresses.public42
Window.Addresses.pair_le_rent
Window.Addresses.price_limit
Window.Addresses.lift_record
Window.Addresses.wide_cover
Window.Addresses.separate_wide
Window.Addresses.wide_unique
Window.Addresses.all_137
Window.Addresses.continue_side
Window.Addresses.to_other
Window.Addresses.record_shape
Window.Addresses.Same.missing
Window.Addresses.Same.rent_eq
Window.Addresses.Same.radius_eq
Window.Addresses.Same.total
Window.Addresses.Same.top
Window.Addresses.other_plan
Window.Addresses.any_list_351
Window.Addresses.same_lists
Window.Addresses.same_threshold
Window.Addresses.limits
Window.Addresses.at_274
Window.Addresses.at_274_width
Window.Addresses.Meter.read
Window.Addresses.later_deep
Window.Addresses.exact_return
Window.Addresses.pegs
Window.Addresses.gap3
Window.Addresses.gap16
Window.Addresses.gap18
Window.Addresses.gap20
Window.Addresses.gap22
Window.Addresses.gap42
Window.Addresses.real_return
Window.Addresses.odd_power
Window.Addresses.gap_iff
Window.Addresses.twenty
Window.Addresses.twenty_two
Window.Addresses.counterfeit
Window.Addresses.two_cost
Window.Addresses.before_edge
Window.Addresses.touching_edge""".split()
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
 "BlockRing": "claim-window-odd-blocks/BlockRing.lean",
 "HarmonicPair": "claim-window-odd-blocks/HarmonicPair.lean",
 "Harmonic": "claim-window-odd-blocks/Harmonic.lean",
 "BlockProduct": "claim-window-odd-blocks/BlockProduct.lean",
 "Perturb": "claim-window-odd-blocks/Perturb.lean",
 "Meter": "claim-window-odd-blocks/Meter.lean",
 "Depth": "claim-window-odd-blocks/Depth.lean",
 "OldNumerator": "claim-window-odd-blocks/OldNumerator.lean",
 "Tighter": "claim-window-odd-blocks/Tighter.lean",
 "Savings": "claim-window-odd-blocks/Savings.lean",
 "FourTimes": "claim-window-odd-blocks/FourTimes.lean",
 "LcmBand": "claim-window-odd-blocks/LcmBand.lean",
 "OddFrontier": "claim-window-odd-blocks/OddFrontier.lean",
 "ProductResponse": "claim-window-critical-odd/ProductResponse.lean",
 "ResponseTools": "claim-window-critical-odd/ResponseTools.lean",
 "BlockResponse": "claim-window-critical-odd/BlockResponse.lean",
 "Calibrate": "claim-window-critical-odd/Calibrate.lean",
 "ShortLCM": "claim-window-critical-odd/ShortLCM.lean",
 "SeparationOdd": "claim-window-critical-odd/SeparationOdd.lean",
 "HalfSector": "claim-window-critical-odd/HalfSector.lean",
 "OddDistance": "claim-window-critical-odd/OddDistance.lean",
 "LongLCM": "claim-window-critical-odd/LongLCM.lean",
 "Complement": "claim-window-critical-odd/Complement.lean",
 "OutsideLCM": "claim-window-critical-odd/OutsideLCM.lean",
 "SmallMultipliers": "claim-window-critical-odd/SmallMultipliers.lean",
 "BalancedOdd": "claim-window-critical-odd/BalancedOdd.lean",
 "OneRival": "claim-window-critical-odd/OneRival.lean",
 "OutsideTable": "claim-window-critical-odd/OutsideTable.lean",
 "Block17": "claim-window-critical-odd/Block17.lean",
 "LaterOdd": "claim-window-critical-odd/LaterOdd.lean",
 "ScalePay": "claim-window-critical-odd/ScalePay.lean",
 "FiveSaved": "claim-window-critical-odd/FiveSaved.lean",
 "ParityLaw": "claim-window-critical-odd/ParityLaw.lean",
 "WiderMeter": "claim-window-high-divisors/WiderMeter.lean",
 "CrossProduct": "claim-window-high-divisors/CrossProduct.lean",
 "Chunk": "claim-window-high-divisors/Chunk.lean",
 "InsideSlope": "claim-window-high-divisors/InsideSlope.lean",
 "Resolution": "claim-window-high-divisors/Resolution.lean",
 "QuarterBase": "claim-window-high-divisors/QuarterBase.lean",
 "QuarterWave": "claim-window-high-divisors/QuarterWave.lean",
 "Boundary": "claim-window-high-divisors/Boundary.lean",
 "BoundaryBit": "claim-window-high-divisors/BoundaryBit.lean",
 "RoomBound": "claim-window-high-divisors/RoomBound.lean",
 "ElevenControl": "claim-window-high-divisors/ElevenControl.lean",
 "AllBlocks": "claim-window-high-divisors/AllBlocks.lean",
 "HighRow": "claim-window-high-divisors/HighRow.lean",
 "LiftingCell": "claim-window-high-divisors/LiftingCell.lean",
 "ChooseBit": "claim-window-high-divisors/ChooseBit.lean",
 "FirstExit": "claim-window-high-divisors/FirstExit.lean",
 "OneChoice": "claim-window-high-divisors/OneChoice.lean",
 "ExitWitness": "claim-window-high-divisors/ExitWitness.lean",
 "CompactCount": "claim-window-high-divisors/CompactCount.lean",
 "MonicSamples": "claim-window-priced-nodes/prior/MonicSamples.lean",
 "Crowding": "claim-window-priced-nodes/prior/Crowding.lean",
 "DeepList": "claim-window-priced-nodes/prior/DeepList.lean",
 "All137": "claim-window-priced-nodes/prior/All137.lean",
 "MissingTwo": "claim-window-priced-nodes/prior/MissingTwo.lean",
 "PairCover": "claim-window-priced-nodes/prior/PairCover.lean",
 "Pulse": "claim-window-sixteen/Pulse.lean",
 "Column": "claim-window-sixteen/Column.lean",
 "Period": "claim-window-sixteen/Period.lean",
 "Inverse": "claim-window-sixteen/Inverse.lean"
}
CORE_MODULES=list(PRIOR)+"NodePrice VariableCover WeightedFormula WeakSplit DifferenceProducts LocalDigits KeepGoing ExactProfiles OneBitShort CellSize LastOverlap FirstStable PublicMeter ScaleFloor IntegerModels FriendlyCounter WhatMustTravel FreeAddress Responsive BlankPlaces ShortTable PowersOnly FreeFamily Touching PriceOfPair MeterPair ThirteenZeros LocalBudget MoreClocks LongVoices SharedAddresses NoCheaperList ShortAndLong RowReturn BothDirections ThresholdEdge AddressPriceAudit".split()
PRIOR.update({
 "Resume": "claim-window-sixteen/Resume.lean",
 "Handoff": "claim-window-sixteen/Handoff.lean",
 "Gap": "claim-window-sixteen/Gap.lean",
 "PascalError": "claim-window-two-readings/PascalError.lean",
 "Curvature": "claim-window-two-readings/Curvature.lean",
 "TwoReadings": "claim-window-two-readings/TwoReadings.lean",
 "LinearClass": "claim-window-two-readings/LinearClass.lean",
 "Route": "claim-window-two-readings/Route.lean",
 "Stable": "claim-window-two-readings/Stable.lean",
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
 "ForkFlow": "claim-window-stable/ForkFlow.lean"
})
MODULES=list(PRIOR)+"NodePrice VariableCover WeightedFormula WeakSplit DifferenceProducts LocalDigits KeepGoing ExactProfiles OneBitShort CellSize LastOverlap FirstStable PublicMeter ScaleFloor IntegerModels FriendlyCounter WhatMustTravel FreeAddress Responsive BlankPlaces ShortTable PowersOnly FreeFamily Touching PriceOfPair MeterPair ThirteenZeros LocalBudget MoreClocks LongVoices SharedAddresses NoCheaperList ShortAndLong RowReturn BothDirections ThresholdEdge AddressPriceAudit Receiver FlowPriceAudit".split()
NAMES=CORE_NAMES+"""Window.Addresses.positions
Window.Addresses.response_names
Window.Addresses.response_number
Window.Addresses.next_one
Window.Addresses.allocation_137
Window.Addresses.receiver_137
Window.Addresses.receiver_odd137""".split()

def need(ok,msg):
    if not ok:raise RuntimeError(msg)


def digest(p):
    with p.open("rb") as f:return hashlib.file_digest(f,"sha256").hexdigest()


def source(m):
    if m in PRIOR:
        local=ROOT/"prior"/(m+".lean")
        return local if local.is_file() else ROOT.parent/PRIOR[m]
    return ROOT/(m+".lean")


def pins(modules=MODULES):
    return {m+".lean":digest(source(m)) for m in modules}


def verify(skip_export=False,controls=False,core=False):
    modules,names,pinfile=(CORE_MODULES,CORE_NAMES,"pins.json") if core else (MODULES,NAMES,"all-pins.json")
    files=json.loads((ROOT/pinfile).read_bytes())
    need(files==pins(modules),"Changed source bytes")
    print("Matched",len(files),"source files",flush=True)
    with tempfile.TemporaryDirectory(prefix="priced-nodes-") as tmp:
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
            report=run("lean","-j1","-s65536","-DwarningAsError=true","-o",m+".olean",file)
            if m in ("AddressPriceAudit","FlowPriceAudit"):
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
        if controls:
            local=d/"tests"
            local.mkdir()
            subprocess.run(["bash",str(ROOT/"controls.sh")],env=dict(env,TESTDIR=str(local)),
                           cwd=local,timeout=300,check=True,stdin=subprocess.DEVNULL)
        if skip_export:return result
        proof=d/"priced-nodes.ndjson"
        with proof.open("xb") as out:
            subprocess.run(["leanexport",modules[-1],"--",*names],env=env,cwd=d,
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
    cli.add_argument("--controls",action="store_true",help="Run the positive and negative examples with Bash")
    cli.add_argument("--core",action="store_true",help="Only the 218 results before the receiver link")
    args=cli.parse_args()
    if args.controls and args.core:cli.error("Run controls on the whole study")
    previous=ROOT/("replayed.json" if args.core else "all-replay.json")
    old=json.loads(previous.read_bytes()) if previous.is_file() else None
    record=verify(args.compile_only,args.controls,args.core)
    if args.save:
        with args.save.open("x",encoding="utf-8") as out:
            json.dump(record,out,indent=2)
            out.write("\n")
    if old:
        need(all(old[k]==record[k] for k in ("sources","targets","axioms")),"Bundled record differs")
    if old and not args.compile_only:
        print("Same exported bytes as the bundled check:",old["export"]==record["export"])
    print("PASS",len(record["targets"]),"targets with",len(record.get("readers",[])),"export readers")
