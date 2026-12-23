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
CORE_NAMES="""Window.Spill.cast_val
Window.Spill.degree_two
Window.Spill.recover
Window.Spill.tight
Window.Spill.retain
Window.Spill.error_step
Window.Spill.smooth_step
Window.Spill.at_base
Window.Spill.at_x
Window.Spill.off_cast
Window.Spill.probe_close
Window.Spill.observed
Window.Spill.Proof.fits
Window.Spill.with_unit
Window.Spill.gap_exact
Window.Spill.living_product
Window.Spill.fit_eval
Window.Spill.bounded_zone
Window.Spill.local_error
Window.Spill.leading
Window.Spill.cancel_error
Window.Spill.with_odd
Window.Spill.live_rate
Window.Spill.belongs
Window.Spill.Live.neighbors
Window.Spill.Live.choice
Window.Spill.Live.follow_ok
Window.Spill.Live.unique
Window.Spill.capacity
Window.Spill.mem_slice
Window.Spill.whole
Window.Spill.Live.mass
Window.Spill.Fixed.mass
Window.Spill.cut
Window.Spill.partition
Window.Spill.root
Window.Spill.verify
Window.Spill.start_split
Window.Spill.amount
Window.Spill.late_formula
Window.Spill.table
Window.Spill.last
Window.Spill.first_stable
Window.Spill.cost_at
Window.Spill.plus
Window.Spill.twice_exact
Window.Spill.plus_deep
Window.Spill.times_depth
Window.Spill.until_top
Window.Spill.at_top
Window.Spill.Peak.right
Window.Spill.Peak.all_rows
Window.Spill.power_exact
Window.Spill.peak_iff
Window.Spill.roof
Window.Spill.Ceiling.sharp
Window.Spill.samples14
Window.Spill.table14
Window.Spill.verified14
Window.Spill.samples29
Window.Spill.table29
Window.Spill.verified29
Window.Spill.samples46
Window.Spill.table46
Window.Spill.verified46
Window.Spill.samples27
Window.Spill.table27
Window.Spill.verified27
Window.Spill.samples91
Window.Spill.table91
Window.Spill.verified91
Window.Spill.samples123
Window.Spill.table123
Window.Spill.verified123
Window.Spill.roof14
Window.Spill.last_address14
Window.Spill.roof29
Window.Spill.last_address29
Window.Spill.roof46
Window.Spill.last_address46
Window.Spill.roof27
Window.Spill.last_address27
Window.Spill.roof91
Window.Spill.last_address91
Window.Spill.roof123
Window.Spill.last_address123
Window.Spill.Chart.threshold
Window.Spill.Chart.first
Window.Spill.Chart.price
Window.Spill.as_rows
Window.Spill.Chart.turn
Window.Spill.slice_roof
Window.Spill.chart14
Window.Spill.first14
Window.Spill.fork14
Window.Spill.price14
Window.Spill.chart29
Window.Spill.first29
Window.Spill.fork29
Window.Spill.price29
Window.Spill.chart46
Window.Spill.first46
Window.Spill.fork46
Window.Spill.price46
Window.Spill.chart27
Window.Spill.first27
Window.Spill.fork27
Window.Spill.price27
Window.Spill.chart91
Window.Spill.first91
Window.Spill.fork91
Window.Spill.price91
Window.Spill.chart123
Window.Spill.first123
Window.Spill.fork123
Window.Spill.price123
Window.Spill.exact_list
Window.Spill.matching
Window.Spill.required
Window.Spill.away
Window.Spill.bump14
Window.Spill.count14
Window.Spill.outside14
Window.Spill.bump29
Window.Spill.count29
Window.Spill.outside29
Window.Spill.gate14
Window.Spill.gate29
Window.Spill.gate46
Window.Spill.gate27
Window.Spill.gate91
Window.Spill.gate123""".split()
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
 "NodePrice": "claim-window-priced-nodes/NodePrice.lean",
 "VariableCover": "claim-window-priced-nodes/VariableCover.lean",
 "WeightedFormula": "claim-window-priced-nodes/WeightedFormula.lean",
 "WeakSplit": "claim-window-priced-nodes/WeakSplit.lean",
 "DifferenceProducts": "claim-window-priced-nodes/DifferenceProducts.lean",
 "LocalDigits": "claim-window-priced-nodes/LocalDigits.lean",
 "KeepGoing": "claim-window-priced-nodes/KeepGoing.lean",
 "ExactProfiles": "claim-window-priced-nodes/ExactProfiles.lean",
 "OneBitShort": "claim-window-priced-nodes/OneBitShort.lean",
 "CellSize": "claim-window-priced-nodes/CellSize.lean",
 "LastOverlap": "claim-window-priced-nodes/LastOverlap.lean",
 "FirstStable": "claim-window-priced-nodes/FirstStable.lean",
 "PublicMeter": "claim-window-priced-nodes/PublicMeter.lean",
 "Touching": "claim-window-priced-nodes/Touching.lean",
 "PriceOfPair": "claim-window-priced-nodes/PriceOfPair.lean",
 "ScaleFloor": "claim-window-priced-nodes/ScaleFloor.lean",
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
}
CORE_MODULES=list(PRIOR)+"QuadraticLift ThreeProbes LastingDepth LiveRate RowClass Occupancy BinaryCut AllDepths PeakShape PeakTest MissingPair Plan14 Plan29 Plan46 Plan27 Plan91 Plan123 SixCeilings LastFork SixTurns AddressList TwoPeaks SpillAudit".split()

MODULES=CORE_MODULES+"ReturnBit OnlyQuestion ReturnAudit".split()
NAMES=CORE_NAMES+"""Window.Spill.remembered
Window.Spill.resume
Window.Spill.ready14
Window.Spill.ready29
Window.Spill.ready46
Window.Spill.ready27
Window.Spill.ready91
Window.Spill.ready123
Window.Spill.one_bit
Window.Spill.adequate.must
Window.Spill.collision46
Window.Spill.constraints
Window.Spill.repeats.reduced
Window.Spill.no_shorter
Window.Spill.question_repeats
Window.Spill.palette
Window.Spill.four_iff
Window.Spill.two_digits
Window.Spill.bare_count_fails""".split()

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
    with tempfile.TemporaryDirectory(prefix="afterimage-") as tmp:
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
            if m in ("SpillAudit","ReturnAudit"):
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
        proof=d/"afterimage.ndjson"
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
    cli.add_argument("--core",action="store_true",help="Only the 132 results before the count decoder")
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
