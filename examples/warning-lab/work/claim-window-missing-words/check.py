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
NAMES="""Window.Missing.support_iff
Window.Missing.small
Window.Missing.agree
Window.Missing.words_iff
Window.Missing.same_count
Window.Missing.low_places
Window.Missing.arbitrarily_late
Window.Missing.arbitrary_start
Window.Missing.projection
Window.Missing.must_keep
Window.Missing.listed
Window.Missing.still_listed
Window.Missing.inside
Window.Missing.valid_iff
Window.Missing.sits
Window.Missing.entire
Window.Missing.combine
Window.Missing.forever
Window.Missing.verified14
Window.Missing.sieve14
Window.Missing.matches14
Window.Missing.count14
Window.Missing.extra14
Window.Missing.front_check14
Window.Missing.at14
Window.Missing.verified46
Window.Missing.sieve46
Window.Missing.matches46
Window.Missing.count46
Window.Missing.extra46
Window.Missing.front_check46
Window.Missing.at46
Window.Missing.clearing
Window.Missing.root_to_nat
Window.Missing.read_back
Window.Missing.slope_cost
Window.Missing.precise
Window.Missing.stabilize
Window.Missing.separate_wide
Window.Missing.count_roots
Window.Missing.on_time
Window.Missing.same_image
Window.Missing.root_map
Window.Missing.image_subset
Window.Missing.honest_iff
Window.Missing.any_odd
Window.Missing.carry_count
Window.Missing.stripe
Window.Missing.at14_long
Window.Missing.later46
Window.Missing.carry46
Window.Missing.width10
Window.Missing.width11
Window.Missing.width12
Window.Missing.width13
Window.Missing.upper14
Window.Missing.upper46
Window.Missing.small46
Window.Missing.pair46
Window.Missing.lowers
Window.Missing.grows_width
Window.Missing.stronger
Window.Missing.strict_change
Window.Missing.extra_reading
Window.Missing.short14
Window.Missing.short46
Window.Missing.drop14
Window.Missing.drop46
Window.Missing.weak14
Window.Missing.weak46
Window.Missing.at_base
Window.Missing.stay_close
Window.Missing.hold
Window.Missing.at_maximum14
Window.Missing.at_maximum46
Window.Missing.split_witness
Window.Missing.highest
Window.Missing.after14
Window.Missing.after46
Window.Missing.frontier46
Window.Missing.regions
Window.Missing.count14_iff
Window.Missing.count46_iff
Window.Missing.more_addresses
Window.Missing.stable_count
Window.Missing.roots14
Window.Missing.roots46
Window.Missing.cut_seeds
Window.Missing.root_shorter
Window.Missing.sees14
Window.Missing.sees46
Window.Missing.exact14
Window.Missing.exact46
Window.Missing.projected14
Window.Missing.projected46
Window.Missing.exact_sieve
Window.Missing.evaluate
Window.Missing.thresholds
Window.Missing.tiny
Window.Missing.point14_4_2
Window.Missing.point14_4_3
Window.Missing.point14_4_11
Window.Missing.point14_4_12
Window.Missing.point46_6_4
Window.Missing.point46_6_5
Window.Missing.point46_6_6
Window.Missing.point46_7_8
Window.Missing.point46_7_9
Window.Missing.point46_7_10
Window.Missing.point46_7_11
Window.Missing.point46_8_10
Window.Missing.point46_8_11
Window.Missing.at_four
Window.Missing.at_six
Window.Missing.at_seven
Window.Missing.at_eight
Window.Missing.balance
Window.Missing.fake_iff
Window.Missing.all14
Window.Missing.all46
Window.Missing.fakes14
Window.Missing.fakes46
Window.Missing.exact_ten14
Window.Missing.exact_ten46
Window.Missing.address_vanishes
Window.Missing.lacks_root14
Window.Missing.lacks_root46
Window.Missing.ten_reading
Window.Missing.fake10_14
Window.Missing.fake10_46
Window.Missing.pull_back
Window.Missing.same14
Window.Missing.same46
Window.Missing.cannot_follow
Window.Missing.half_exact
Window.Missing.first14
Window.Missing.first46
Window.Missing.copy14
Window.Missing.copy46
Window.Missing.until14
Window.Missing.until46
Window.Missing.late_floor
Window.Missing.arrives
Window.Missing.address46
Window.Missing.nine
Window.Missing.positions
Window.Missing.cost46
Window.Missing.unroll
Window.Missing.extra_read
Window.Missing.around93
Window.Missing.forced_bit
Window.Missing.other_power
Window.Missing.paid_bit
Window.Missing.skip
Window.Missing.special
Window.Missing.deep_label
Window.Missing.identifies
Window.Missing.tell_iff
Window.Missing.catalogue_iff
Window.Missing.forty_five
Window.Missing.all_labels
Window.Missing.shifted
Window.Missing.billed
Window.Missing.exponent_read
Window.Missing.possible
Window.Missing.displayed
Window.Missing.ghosts
Window.Missing.run
Window.Missing.recognition
Window.Missing.tag_exists
Window.Missing.pack
Window.Missing.actual_code
Window.Missing.bits_iff""".split()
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
  "Scan": "claim-window-two-readings/Scan.lean",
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
  "JumpSize": "claim-window-two-readings/JumpSize.lean",
  "Double": "claim-window-two-readings/Double.lean",
  "Climb": "claim-window-two-readings/Climb.lean",
  "HighGate": "claim-window-two-readings/HighGate.lean",
  "Branches": "claim-window-binary/Branches.lean",
  "Binomial": "claim-window-binary/Binomial.lean",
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
  "Seed": "claim-window-ladders/Seed.lean",
  "Extract": "claim-window-ladders/Extract.lean",
  "Collection": "claim-window-ladders/Collection.lean",
  "BandsLive": "claim-window-ladders/BandsLive.lean",
  "ShortList": "claim-window-ladders/ShortList.lean",
  "Heights": "claim-window-finite/Heights.lean",
  "Reduction": "claim-window-finite/Reduction.lean",
  "ForkFlow": "claim-window-stable/ForkFlow.lean",
  "Unknown": "claim-window-settling/Unknown.lean",
  "Lower": "claim-window-settling/Lower.lean",
  "Dichotomy": "claim-window-settling/Dichotomy.lean",
  "Cleared": "claim-window-settling/Cleared.lean",
  "Critical": "claim-window-settling/Critical.lean",
  "Centre": "claim-window-settling/Centre.lean",
  "SharpLine": "claim-window-settling/SharpLine.lean",
  "Equivalence": "claim-window-settling/Equivalence.lean",
  "Readout": "claim-window-settling/Readout.lean",
  "Differences": "claim-window-ladders/Differences.lean",
  "LastDigits": "claim-window-ladders/LastDigits.lean",
  "ShortBands": "claim-window-ladders/ShortBands.lean",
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
  "Front46": "claim-window-roots/Front46.lean",
  "Batch46_0": "claim-window-roots/Batch46_0.lean",
  "Batch46_1": "claim-window-roots/Batch46_1.lean",
  "Batch46_2": "claim-window-roots/Batch46_2.lean",
  "Batch46_3": "claim-window-roots/Batch46_3.lean",
  "Taper": "claim-window-roots/Taper.lean",
  "Weighted": "claim-window-roots/Weighted.lean",
  "NewPairs": "claim-window-roots/NewPairs.lean",
  "SmallerBills": "claim-window-roots/SmallerBills.lean",
  "Reassigned": "claim-window-roots/Reassigned.lean",
  "FortySix": "claim-window-roots/FortySix.lean",
  "OddAddress": "claim-window-address/OddAddress.lean",
  "FourCoefficients": "room-a-stripes/FourCoefficients.lean",
  "Prefix": "room-a-stripes/Prefix.lean",
  "CertifiedDigits": "room-a-stripes/CertifiedDigits.lean",
  "Degree": "room-a-stripes/Degree.lean",
  "Split": "room-a-stripes/Split.lean",
  "DiskCapacity": "room-a-stripes/DiskCapacity.lean",
  "Propagation": "room-a-stripes/Propagation.lean",
  "StripeCongruence": "room-a-stripes/StripeCongruence.lean",
  "FourMissing": "room-a-stripes/FourMissing.lean",
  "StripeRule": "room-a-stripes/StripeRule.lean",
  "StripeInterpolation": "room-a-stripes/StripeInterpolation.lean",
  "ExactSplit": "room-a-stripes/ExactSplit.lean",
  "FirstStripe": "room-a-stripes/FirstStripe.lean",
  "StripeTable": "room-a-stripes/StripeTable.lean",
  "StripeRoots": "room-a-stripes/StripeRoots.lean",
  "StripeOrigin": "room-a-stripes/StripeOrigin.lean",
  "RemainderKernel": "room-a-stripes/RemainderKernel.lean",
  "PositivePhase": "room-a-stripes/PositivePhase.lean",
  "SquareCrossing": "room-a-stripes/SquareCrossing.lean",
  "PhaseBounds": "room-a-stripes/PhaseBounds.lean",
  "PhaseValue": "room-a-stripes/PhaseValue.lean",
  "BaseSegment": "room-a-stripes/BaseSegment.lean",
  "PhaseEdges": "room-a-stripes/PhaseEdges.lean",
  "PhaseRoot": "room-a-stripes/PhaseRoot.lean",
  "PhaseCount": "room-a-stripes/PhaseCount.lean",
  "Deadline": "claim-window-settling/Deadline.lean",
  "AlwaysSimple": "room-a-stripes/AlwaysSimple.lean",
  "NoSingle": "room-a-stripes/NoSingle.lean",
  "ParityLogic": "room-a-stripes/ParityLogic.lean",
  "OrderTwo": "room-a-stripes/OrderTwo.lean",
  "LinearDisk": "room-a-stripes/LinearDisk.lean",
  "ThinLevel": "room-a-stripes/ThinLevel.lean",
  "EvenConditional": "room-a-stripes/EvenConditional.lean",
  "FiniteCriterion": "room-a-stripes/FiniteCriterion.lean",
  "WordCriterion": "room-a-stripes/WordCriterion.lean"
}
MODULES=list(PRIOR)+"Buckets Catch Endless Seeds14 Seeds46 RootWindow Zoom OneToOne ShortBand PlateauCount Held Loose Windows Labels ExactSieve ShortCuts FalseTotals Ghost SameBranch HalfwayEcho LaterLabels FortySixCost LastPlace SkipAhead FromExponent Bit101 SixBits MissingAudit".split()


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
    with tempfile.TemporaryDirectory(prefix="missing-") as tmp:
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
            flags=["-DautoImplicit=false"] if PRIOR.get(m,"").startswith("room-a-stripes/") else []
            report=run("lean","-j2","-DwarningAsError=true",*flags,"-o",m+".olean",file)
            if m=="MissingAudit":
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
        proof=d/"missing.ndjson"
        with proof.open("xb") as out:
            subprocess.run(["leanexport","MissingAudit","--",*NAMES],env=env,cwd=d,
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
