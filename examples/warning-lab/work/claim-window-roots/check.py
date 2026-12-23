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
NAMES="""Window.Roots.binary_monic
Window.Roots.binary_degree
Window.Roots.places_iff
Window.Roots.view_dvd
Window.Roots.norm_dvd
Window.Roots.distance_eq
Window.Roots.nearby
Window.Roots.place_at_hit
Window.Roots.inject_at
Window.Roots.tail_injects
Window.Roots.signed_resultant
Window.Roots.left_value
Window.Roots.right_value
Window.Roots.push_root
Window.Roots.map_discr
Window.Roots.remove_sq
Window.Roots.linear
Window.Roots.quadratic
Window.Roots.count_le
Window.Roots.count_step
Window.Roots.residual
Window.Roots.defect
Window.Roots.forced_success
Window.Roots.zero_simple
Window.Roots.simple_iff_passed
Window.Roots.pattern
Window.Roots.row_view
Window.Roots.cell_iff
Window.Roots.cell_word
Window.Roots.cell_exists
Window.Roots.unique_in_cell
Window.Roots.root_bound
Window.Roots.owns_label
Window.Roots.shared
Window.Roots.all_used
Window.Roots.exact_count
Window.Roots.common_count
Window.Roots.forest_pattern
Window.Roots.certified_tail
Window.Roots.Certificate.equal
Window.Roots.Certificate.discriminant
Window.Roots.Certificate.square_iff
Window.Roots.Certificate.tail_count
Window.Roots.no_one_missing
Window.Roots.failure_excludes
Window.Roots.probe_iff
Window.Roots.cap_spec
Window.Roots.cap_invariant
Window.Roots.cap_range
Window.Roots.roots2
Window.Roots.roots3
Window.Roots.roots14
Window.Roots.roots27
Window.Roots.roots29
Window.Roots.roots46
Window.Roots.short_fail
Window.Roots.seventeen
Window.Roots.roots78
Window.Roots.roots91
Window.Roots.roots110
Window.Roots.roots123
Window.Roots.cubic_degree
Window.Roots.cubic_disc
Window.Roots.no_binary_root
Window.Roots.square_control
Window.Roots.geometric
Window.Roots.shift_bound
Window.Roots.taper
Window.Roots.radius_bound
Window.Roots.small_entry
Window.Roots.Envelope.reduce
Window.Roots.Envelope.finish
Window.Roots.cheap_reduction
Window.Roots.tight_pair
Window.Roots.tight_short
Window.Roots.tight_long
Window.Roots.cheaper
Window.Roots.short_wr
Window.Roots.short_survivor
Window.Roots.small_overhead
Window.Roots.pay_fixed
Window.Roots.near_bill
Window.Roots.far_price
Window.Roots.far_bill
Window.Roots.earlier_pair
Window.Roots.earlier_suffix
Window.Roots.early_injection
Window.Roots.early_bound
Window.Roots.whole_list
Window.Roots.both_costs
Window.Roots.switches
Window.Roots.fourteen
Window.Roots.multiplier
Window.Roots.tail_fourteen
Window.Roots.census46
Window.Roots.count46
Window.Roots.entries46
Window.Roots.batch0
Window.Roots.batch1
Window.Roots.batch2
Window.Roots.batch3
Window.Roots.new_cost
Window.Roots.reduced_count
Window.Roots.nonsquare46
Window.Roots.length46
Window.Roots.pass46
Window.Roots.finite46
Window.Roots.total46
Window.Roots.row93
Window.Roots.missing
Window.Roots.pair14
Window.Roots.pair27
Window.Roots.pair29
Window.Roots.pair46
Window.Roots.pair78
Window.Roots.pair91
Window.Roots.pair110
Window.Roots.pair123
Window.Roots.sharp_drop
Window.Roots.threshold_cap
Window.Roots.nonsquare_bound
Window.Roots.standard_count
Window.Roots.membership
Window.Roots.forty_six""".split()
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
    "JumpSize": "claim-window-two-readings/JumpSize.lean",
    "Double": "claim-window-two-readings/Double.lean",
    "LiftBound": "claim-window-sixteen/LiftBound.lean",
    "Climb": "claim-window-two-readings/Climb.lean",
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
    "Ending": "claim-window-ladders/Ending.lean",
    "Atlas": "claim-window-ladders/Atlas.lean",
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
    "Exceptional": "claim-window-settling/Exceptional.lean",
    "HighGate": "claim-window-two-readings/HighGate.lean",
    "BandsLive": "claim-window-ladders/BandsLive.lean",
    "ShortList": "claim-window-ladders/ShortList.lean",
    "Heights": "claim-window-finite/Heights.lean",
    "Reduction": "claim-window-finite/Reduction.lean",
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
    "Single": "claim-window-slots/Single.lean"
}
MODULES=list(PRIOR)+"Arrival LinearStep QuadraticTest MissingPair Decision Cells CountBoth Certified SmallTrees Tree78 Tree91 Tree110 Tree123 SquareControl Taper Weighted NewPairs SmallerBills Reassigned Thresholds Front46 Batch46_0 Batch46_1 Batch46_2 Batch46_3 FortySix Crossing RootAudit".split()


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
    with tempfile.TemporaryDirectory(prefix="root-count-") as tmp:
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
            if m=="RootAudit":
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
        proof=d/"root-count.ndjson"
        with proof.open("xb") as out:
            subprocess.run(["leanexport","RootAudit","--",*NAMES],env=env,cwd=d,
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
