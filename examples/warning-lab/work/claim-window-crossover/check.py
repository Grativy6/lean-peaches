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
NAMES="""Window.CrossRoom.carry
Window.CrossRoom.local_loss
Window.CrossRoom.all_twenty_one
Window.CrossRoom.fourth
Window.CrossRoom.progression
Window.CrossRoom.concrete
Window.CrossRoom.whole_if
Window.CrossRoom.outside""".split()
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
    "Reassigned": "claim-window-roots/Reassigned.lean",
    "Thresholds": "claim-window-roots/Thresholds.lean",
    "FourCoefficients": "room-a-stripes/FourCoefficients.lean",
    "Prefix": "room-a-stripes/Prefix.lean",
    "CertifiedDigits": "room-a-stripes/CertifiedDigits.lean",
    "Degree": "room-a-stripes/Degree.lean",
    "Split": "room-a-stripes/Split.lean",
    "DiskCapacity": "room-a-stripes/DiskCapacity.lean",
    "Propagation": "room-a-stripes/Propagation.lean",
    "FourMissing": "room-a-stripes/FourMissing.lean",
    "StripeInterpolation": "room-a-stripes/StripeInterpolation.lean",
    "StripeCongruence": "room-a-stripes/StripeCongruence.lean",
    "StripeRule": "room-a-stripes/StripeRule.lean",
    "StripeTable": "room-a-stripes/StripeTable.lean",
    "StripeRoots": "room-a-stripes/StripeRoots.lean"
}
MODULES=list(PRIOR)+"StripesToHits JoinAudit".split()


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
    with tempfile.TemporaryDirectory(prefix="join-") as tmp:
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
            if m=="JoinAudit":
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
        proof=d/"join.ndjson"
        with proof.open("xb") as out:
            subprocess.run(["leanexport","JoinAudit","--",*NAMES],env=env,cwd=d,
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
