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
NAMES="""Window.Derivative.pos
Window.Derivative.smaller
Window.Derivative.mul
Window.Derivative.zero_view
Window.Derivative.same_view
Window.Derivative.linear_near
Window.Derivative.trade
Window.Derivative.number
Window.Derivative.at_address
Window.Derivative.residue
Window.Derivative.membership
Window.Derivative.address_of
Window.Derivative.continue_at
Window.Derivative.visible_order
Window.Derivative.lower_norm
Window.Derivative.lift_one
Window.Derivative.default_safe
Window.Derivative.root_value
Window.Derivative.pass_iff
Window.Derivative.derivative_visible
Window.Derivative.at_root
Window.Derivative.distinct
Window.Derivative.finds
Window.Derivative.room
Window.Derivative.pass_at
Window.Derivative.all_passes
Window.Derivative.union_eq
Window.Derivative.on_branch
Window.Derivative.apart
Window.Derivative.count
Window.Derivative.first_branch
Window.Derivative.cap
Window.Derivative.one_pass
Window.Derivative.inhabited
Window.Derivative.count_pos
Window.Derivative.prefix_low
Window.Derivative.prefix_bound
Window.Derivative.earlier_prefix
Window.Derivative.addr_matches
Window.Derivative.add_at
Window.Derivative.shifted
Window.Derivative.prefix_passes
Window.Derivative.first_split
Window.Derivative.peak_attained
Window.Derivative.peak_le
Window.Derivative.wide
Window.Derivative.last_le
Window.Derivative.until_last
Window.Derivative.after_last
Window.Derivative.separated
Window.Derivative.has_start
Window.Derivative.first_le
Window.Derivative.distinct_iff
Window.Derivative.exact_window
Window.Derivative.rectangles
Window.Derivative.shifted_mod
Window.Derivative.ordinary_step
Window.Derivative.stays
Window.Derivative.paired
Window.Derivative.price
Window.Derivative.cheapest
Window.Derivative.higher_price
Window.Derivative.minimum_test
Window.Derivative.response_survives
Window.Derivative.response_root
Window.Derivative.minimum_exists
Window.Derivative.one_per
Window.Derivative.cheapest_card
Window.Derivative.floor_bound
Window.Derivative.double_rule
Window.Derivative.readings
Window.Derivative.measured
Window.Derivative.end_count
Window.Derivative.not_too_expensive
Window.Derivative.all_prices
Window.Derivative.difference
Window.Derivative.histogram
Window.Derivative.sample_eq
Window.Derivative.measure_eq
Window.Derivative.computed
Window.Derivative.jet_eq
Window.Derivative.repeat_eval
Window.Derivative.safe_iff
Window.Derivative.achievable
Window.Derivative.no_extras
Window.Derivative.need_mono
Window.Derivative.complete_iff
Window.Derivative.all_depths
Window.Derivative.eventually_exact
Window.Derivative.reference
Window.Derivative.checkWindow_iff
Window.Derivative.same_branch
Window.Derivative.local_length
Window.Derivative.local_pass
Window.Derivative.Ready.wide
Window.Derivative.Ready.passes
Window.Derivative.Ready.cover
Window.Derivative.Ready.count
Window.Derivative.Surveyed.holds
Window.Derivative.Surveyed.ready
Window.Derivative.Surveyed.each
Window.Derivative.Surveyed.table
Window.Derivative.Surveyed.maximum
Window.Derivative.Surveyed.sum
Window.Derivative.Surveyed.profile
Window.Derivative.Surveyed.output
Window.Derivative.isolate
Window.Derivative.from_three
Window.Derivative.three_general
Window.Derivative.Ready.three
Window.Derivative.Ready.shift
Window.Derivative.Ready.start
Window.Derivative.doubles
Window.Derivative.fee_iff
Window.Derivative.fee14
Window.Derivative.surveyed14
Window.Derivative.peak14
Window.Derivative.profile14
Window.Derivative.readings14
Window.Derivative.center14
Window.Derivative.three14
Window.Derivative.fee46
Window.Derivative.surveyed46
Window.Derivative.peak46
Window.Derivative.profile46
Window.Derivative.readings46
Window.Derivative.center46
Window.Derivative.three46
Window.Derivative.two_cap
Window.Derivative.two_response
Window.Derivative.two_full
Window.Derivative.two_roots
Window.Derivative.two_start
Window.Derivative.two_ready
Window.Derivative.two_radius
Window.Derivative.two_counts
Window.Derivative.two_need
Window.Derivative.two_window""".split()
ALLOWED={"propext","Classical.choice","Quot.sound"}
PRIOR={
  "Heights": "claim-window-finite/Heights.lean",
  "Reduction": "claim-window-finite/Reduction.lean",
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
  "Arrival": "claim-window-roots/Arrival.lean",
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
  "OddAddress": "claim-window-address/OddAddress.lean",
  "Packing": "claim-window-address/Packing.lean",
  "Buckets": "claim-window-missing-words/Buckets.lean",
  "Catch": "claim-window-missing-words/Catch.lean",
  "Endless": "claim-window-missing-words/Endless.lean",
  "Seeds14": "claim-window-missing-words/Seeds14.lean",
  "Seeds46": "claim-window-missing-words/Seeds46.lean",
  "ShortBand": "claim-window-missing-words/ShortBand.lean",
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
  "LinearStep": "claim-window-roots/LinearStep.lean",
  "QuadraticTest": "claim-window-roots/QuadraticTest.lean",
  "MissingPair": "claim-window-roots/MissingPair.lean",
  "Exceptional": "claim-window-settling/Exceptional.lean",
  "Decision": "claim-window-roots/Decision.lean",
  "Ending": "claim-window-ladders/Ending.lean",
  "Atlas": "claim-window-ladders/Atlas.lean",
  "Cells": "claim-window-roots/Cells.lean",
  "CountBoth": "claim-window-roots/CountBoth.lean",
  "AlwaysSimple": "room-a-stripes/AlwaysSimple.lean",
  "FourCoefficients": "room-a-stripes/FourCoefficients.lean",
  "Prefix": "room-a-stripes/Prefix.lean",
  "CertifiedDigits": "room-a-stripes/CertifiedDigits.lean",
  "Degree": "room-a-stripes/Degree.lean",
  "Split": "room-a-stripes/Split.lean",
  "DiskCapacity": "room-a-stripes/DiskCapacity.lean",
  "NoSingle": "room-a-stripes/NoSingle.lean",
  "ParityLogic": "room-a-stripes/ParityLogic.lean",
  "Propagation": "room-a-stripes/Propagation.lean",
  "FourMissing": "room-a-stripes/FourMissing.lean",
  "StripeInterpolation": "room-a-stripes/StripeInterpolation.lean",
  "StripeCongruence": "room-a-stripes/StripeCongruence.lean",
  "StripeRule": "room-a-stripes/StripeRule.lean",
  "StripeTable": "room-a-stripes/StripeTable.lean",
  "StripeRoots": "room-a-stripes/StripeRoots.lean",
  "OrderTwo": "room-a-stripes/OrderTwo.lean",
  "LinearDisk": "room-a-stripes/LinearDisk.lean",
  "ThinLevel": "room-a-stripes/ThinLevel.lean",
  "EvenConditional": "room-a-stripes/EvenConditional.lean",
  "ExactSplit": "room-a-stripes/ExactSplit.lean",
  "FiniteCriterion": "room-a-stripes/FiniteCriterion.lean",
  "WordCriterion": "room-a-stripes/WordCriterion.lean",
  "FirstStripe": "room-a-stripes/FirstStripe.lean",
  "StripeOrigin": "room-a-stripes/StripeOrigin.lean",
  "RootWindow": "claim-window-missing-words/RootWindow.lean",
  "Zoom": "claim-window-missing-words/Zoom.lean",
  "OneToOne": "claim-window-missing-words/OneToOne.lean",
  "PlateauCount": "claim-window-missing-words/PlateauCount.lean",
  "Held": "claim-window-missing-words/Held.lean",
  "Loose": "claim-window-missing-words/Loose.lean",
  "Windows": "claim-window-missing-words/Windows.lean",
  "Labels": "claim-window-missing-words/Labels.lean",
  "ExactSieve": "claim-window-missing-words/ExactSieve.lean"
}
MODULES=list(PRIOR)+"LocalSlope Copies FirstMatch DerivativeGate ExactBalls NeverEmpty ArbitraryShift SharpWindow LiftPrice SimpleAddresses FirstLayer TwoCounts Survey Threshold Branch SeedPrices ThreeWidths Examples DyadicWindow DerivativeAudit".split()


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
    with tempfile.TemporaryDirectory(prefix="derivative-") as tmp:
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
            if m=="DerivativeAudit":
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
        proof=d/"derivative.ndjson"
        with proof.open("xb") as out:
            subprocess.run(["leanexport","DerivativeAudit","--",*NAMES],env=env,cwd=d,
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
