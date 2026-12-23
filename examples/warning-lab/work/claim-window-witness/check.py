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
NAMES="""Window.Witness.gain_expanded
Window.Witness.gain_pos
Window.Witness.gain_reduced
Window.Witness.pass_of_gain
Window.Witness.peak
Window.Witness.pass_iff_gain
Window.Witness.Fits.spare
Window.Witness.Fits.short
Window.Witness.Fits.degree
Window.Witness.Fits.expense
Window.Witness.Fits.minimum
Window.Witness.Fits.gain
Window.Witness.necessary
Window.Witness.floor_test
Window.Witness.usable
Window.Witness.choose_turns
Window.Witness.pay_at_scale
Window.Witness.sufficient
Window.Witness.all_later
Window.Witness.budget_iff
Window.Witness.unbounded_iff
Window.Witness.more_at
Window.Witness.upward
Window.Witness.exact_minimum
Window.Witness.completed
Window.Witness.square_price
Window.Witness.pay_iff
Window.Witness.price_iff
Window.Witness.lengths
Window.Witness.triangle_test
Window.Witness.at_scale
Window.Witness.equality_family
Window.Witness.straight
Window.Witness.exact_meeting
Window.Witness.one_bit
Window.Witness.rate_iff
Window.Witness.positive_length
Window.Witness.length_mono
Window.Witness.length_iff
Window.Witness.toward_hit
Window.Witness.toward_same
Window.Witness.nine
Window.Witness.ten
Window.Witness.same16
Window.Witness.first16
Window.Witness.no_nine_same
Window.Witness.hit_rich
Window.Witness.has_pair
Window.Witness.impossible
Window.Witness.no_later_hit
Window.Witness.simple_class
Window.Witness.binary_roots
Window.Witness.shared_low
Window.Witness.count_rich
Window.Witness.exclude_from_sample
Window.Witness.stop_plenty
Window.Witness.bounded_class
Window.Witness.finite_plenty
Window.Witness.ten_zeros
Window.Witness.dyadic_floor
Window.Witness.end_once
Window.Witness.thin
Window.Witness.sqrt16
Window.Witness.rare16
Window.Witness.following_zero
Window.Witness.alert_iff
Window.Witness.same_low
Window.Witness.drop_zeros
Window.Witness.flag_word
Window.Witness.run_iff
Window.Witness.proof0
Window.Witness.proof1
Window.Witness.proof2
Window.Witness.proof3
Window.Witness.proof4
Window.Witness.proof5
Window.Witness.proof6
Window.Witness.proof7
Window.Witness.proof8
Window.Witness.proof9
Window.Witness.proof10
Window.Witness.proof11
Window.Witness.proof12
Window.Witness.proof13
Window.Witness.proof14
Window.Witness.proof15
Window.Witness.checked
Window.Witness.record21_iff
Window.Witness.record22_iff
Window.Witness.through19
Window.Witness.mark21
Window.Witness.mark22
Window.Witness.at33
Window.Witness.top
Window.Witness.flagged
Window.Witness.winners
Window.Witness.three_lengths
Window.Witness.three_depths
Window.Witness.tight_depth
Window.Witness.unique_record
Window.Witness.tight_all
Window.Witness.no_early
Window.Witness.all_parameters
Window.Witness.best_constant
Window.Witness.second_constant
Window.Witness.late
Window.Witness.agree
Window.Witness.against
Window.Witness.first_order
Window.Witness.covered
Window.Witness.ready1
Window.Witness.ready2
Window.Witness.ready3
Window.Witness.ready4
Window.Witness.ready5
Window.Witness.ready6
Window.Witness.ready7
Window.Witness.ready8
Window.Witness.ready9
Window.Witness.nine_ranges
Window.Witness.stretched
Window.Witness.wide_prices
Window.Witness.infinite_range
Window.Witness.lone
Window.Witness.single_occupancy
Window.Witness.sixteen_places
Window.Witness.every_extra
Window.Witness.shuts
Window.Witness.one_hit_if_covered
Window.Witness.all_places
Window.Witness.spotted_iff
Window.Witness.same_marker
Window.Witness.persistent
Window.Witness.all_extra_spotted
Window.Witness.identified
Window.Witness.classification
Window.Witness.remaining
Window.Witness.unusual
Window.Witness.usual
Window.Witness.small_except
Window.Witness.small_injection
Window.Witness.true_subset
Window.Witness.witnessed
Window.Witness.no_false
Window.Witness.sample_costs
Window.Witness.unique_excess
Window.Witness.second_iff""".split()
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
    "Stable": "claim-window-two-readings/Stable.lean",
    "FullBranch": "claim-window-two-readings/FullBranch.lean",
    "Continue": "claim-window-two-readings/Continue.lean",
    "JumpSize": "claim-window-two-readings/JumpSize.lean",
    "Double": "claim-window-two-readings/Double.lean",
    "LiftBound": "claim-window-sixteen/LiftBound.lean",
    "Climb": "claim-window-two-readings/Climb.lean",
    "Bands": "claim-window-two-readings/Bands.lean",
    "Last0": "claim-window-two-readings/Last0.lean",
    "Last1": "claim-window-two-readings/Last1.lean",
    "Last2": "claim-window-two-readings/Last2.lean",
    "Last3": "claim-window-two-readings/Last3.lean",
    "MillionBits": "claim-window-two-readings/MillionBits.lean",
    "Heights": "claim-window-finite/Heights.lean",
    "Reduction": "claim-window-finite/Reduction.lean",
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
    "NewPairs": "claim-window-roots/NewPairs.lean"
}
MODULES=list(PRIOR)+"Budget Necessity WholeTail Universal Lengths Equality Rate Threshold Exclusion BinaryClasses NearMiss Thin ZeroRun SixteenScreen CheckRuns0 CheckRuns1 CheckRuns2 CheckRuns3 FourFlags RunnerUp NoEarly TestZero NineRanges InfiniteRange FirstFailure LongRuns Duty Findings WitnessAudit".split()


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
    with tempfile.TemporaryDirectory(prefix="witness-") as tmp:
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
            report=run("lean","-j1","-DwarningAsError=true","-o",m+".olean",file)
            if m=="WitnessAudit":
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
        proof=d/"witness.ndjson"
        with proof.open("xb") as out:
            subprocess.run(["leanexport","WitnessAudit","--",*NAMES],env=env,cwd=d,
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
