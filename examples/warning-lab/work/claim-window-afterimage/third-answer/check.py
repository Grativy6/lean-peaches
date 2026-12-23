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
NAMES="""Window.Spill.scan_ok
Window.Spill.short_ok
Window.Spill.prefix_ok
Window.Spill.eleven_valid
Window.Spill.tail11
Window.Spill.from_chart
Window.Spill.rows11
Window.Spill.rows14
Window.Spill.rows29
Window.Spill.rows46
Window.Spill.rows27
Window.Spill.rows91
Window.Spill.rows123
Window.Spill.NamesFuture.edge
Window.Spill.three_edges
Window.Spill.at_least_three
Window.Spill.locate
Window.Spill.shared_clock
Window.Spill.exact_width
Window.Spill.two_bits
Window.Spill.each_limit
Window.Spill.no_uniform_bit
Window.Spill.all_limits_obstruction""".split()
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
 "ForkFlow": "claim-window-stable/ForkFlow.lean",
 "QuadraticLift": "claim-window-afterimage/QuadraticLift.lean",
 "ThreeProbes": "claim-window-afterimage/ThreeProbes.lean",
 "LastingDepth": "claim-window-afterimage/LastingDepth.lean",
 "LiveRate": "claim-window-afterimage/LiveRate.lean",
 "RowClass": "claim-window-afterimage/RowClass.lean",
 "Occupancy": "claim-window-afterimage/Occupancy.lean",
 "BinaryCut": "claim-window-afterimage/BinaryCut.lean",
 "AllDepths": "claim-window-afterimage/AllDepths.lean",
 "PeakShape": "claim-window-afterimage/PeakShape.lean",
 "PeakTest": "claim-window-afterimage/PeakTest.lean",
 "MissingPair": "claim-window-afterimage/MissingPair.lean",
 "Plan14": "claim-window-afterimage/Plan14.lean",
 "Plan29": "claim-window-afterimage/Plan29.lean",
 "Plan46": "claim-window-afterimage/Plan46.lean",
 "Plan27": "claim-window-afterimage/Plan27.lean",
 "Plan91": "claim-window-afterimage/Plan91.lean",
 "Plan123": "claim-window-afterimage/Plan123.lean",
 "SixCeilings": "claim-window-afterimage/SixCeilings.lean",
 "LastFork": "claim-window-afterimage/LastFork.lean",
 "SixTurns": "claim-window-afterimage/SixTurns.lean",
 "AddressList": "claim-window-afterimage/AddressList.lean",
 "TwoPeaks": "claim-window-afterimage/TwoPeaks.lean",
 "SpillAudit": "claim-window-afterimage/SpillAudit.lean",
 "ReturnBit": "claim-window-afterimage/ReturnBit.lean",
 "OnlyQuestion": "claim-window-afterimage/OnlyQuestion.lean",
 "ReturnAudit": "claim-window-afterimage/ReturnAudit.lean"
}
MODULES=list(PRIOR)+"ShortCount CountTable ThreeAnswers SeparateQuestions TriangleAudit".split()

def need(ok,msg):
    if not ok:raise RuntimeError(msg)


def digest(p):
    with p.open("rb") as f:return hashlib.file_digest(f,"sha256").hexdigest()


def source(m):
    if m in PRIOR:
        local=ROOT/"prior"/(m+".lean")
        return local if local.is_file() else ROOT.parents[1]/PRIOR[m]
    return ROOT/(m+".lean")


def pins(modules=MODULES):
    return {m+".lean":digest(source(m)) for m in modules}


def verify(skip_export=False,controls=False):
    modules,names,pinfile=MODULES,NAMES,"pins.json"
    files=json.loads((ROOT/pinfile).read_bytes())
    need(files==pins(modules),"Changed source bytes")
    print("Matched",len(files),"source files",flush=True)
    with tempfile.TemporaryDirectory(prefix="three-labels-") as tmp:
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
            if m=="TriangleAudit":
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
        proof=d/"three-labels.ndjson"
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
    print("PASS",len(record["targets"]),"targets with",len(record.get("readers",[])),"export readers")
