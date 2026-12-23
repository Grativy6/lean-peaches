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
NAMES="""Window.Signs.all_rows
Window.Signs.displaced
Window.Signs.shifted16
Window.Signs.neighbor16
Window.Signs.reflected
Window.Signs.strip_seven
Window.Signs.quotient_dvd
Window.Signs.sign_law
Window.Signs.transfer
Window.Signs.predictable
Window.Signs.record_eq
Window.Signs.shift_same
Window.Signs.seed_data
Window.Signs.base_digits
Window.Signs.test_bit
Window.Signs.ten
Window.Signs.coprime_from
Window.Signs.rough
Window.Signs.among
Window.Signs.dist_dvd
Window.Signs.not_small
Window.Signs.shared
Window.Signs.listed
Window.Signs.group_spec
Window.Signs.block0
Window.Signs.block1
Window.Signs.block2
Window.Signs.block3
Window.Signs.block4
Window.Signs.block5
Window.Signs.block6
Window.Signs.block7
Window.Signs.block8
Window.Signs.every
Window.Signs.to_prime
Window.Signs.decode
Window.Signs.seven
Window.Signs.separate
Window.Signs.absent
Window.Signs.first_two
Window.Signs.lift_divisor
Window.Signs.cut
Window.Signs.power_step
Window.Signs.row_square
Window.Signs.source
Window.Signs.simple
Window.Signs.fixed17
Window.Signs.fixed19
Window.Signs.fixed31
Window.Signs.fixed127
Window.Signs.three_terms
Window.Signs.both43
Window.Signs.no_17_1
Window.Signs.no_17_9
Window.Signs.no_19_1
Window.Signs.no_19_77
Window.Signs.no_31_1
Window.Signs.no_31_6
Window.Signs.no_31_11
Window.Signs.no_127_1
Window.Signs.no_127_15
Window.Signs.ev_plus
Window.Signs.ev_by
Window.Signs.ev_mul
Window.Signs.ev_zero
Window.Signs.ev_equal
Window.Signs.last_unit
Window.Signs.fall_ok
Window.Signs.total_ok
Window.Signs.zero_at
Window.Signs.update
Window.Signs.walk_sound
Window.Signs.no_row
Window.Signs.advance
Window.Signs.from_cycle
Window.Signs.misses
Window.Signs.take_class
Window.Signs.prime7937
Window.Signs.reject7937_2394_checked
Window.Signs.line2_0
Window.Signs.prime353
Window.Signs.reject353_217_checked
Window.Signs.line2_1
Window.Signs.reject7937_5379_checked
Window.Signs.line2_2
Window.Signs.reject7937_3276_checked
Window.Signs.line2_3
Window.Signs.reject353_337_checked
Window.Signs.line2_4
Window.Signs.line2_5
Window.Signs.prime1409
Window.Signs.reject1409_544_checked
Window.Signs.line2_6
Window.Signs.line2_7
Window.Signs.line2_8
Window.Signs.prime2729
Window.Signs.reject2729_998_checked
Window.Signs.line2_9
Window.Signs.cutoff2
Window.Signs.prime541
Window.Signs.reject541_332_checked
Window.Signs.line3_0
Window.Signs.reject541_46_checked
Window.Signs.line3_1
Window.Signs.prime331
Window.Signs.reject331_207_checked
Window.Signs.line3_2
Window.Signs.reject331_267_checked
Window.Signs.line3_3
Window.Signs.cutoff3
Window.Signs.prime101
Window.Signs.reject101_10_checked
Window.Signs.line5_0
Window.Signs.cutoff5
Window.Signs.prime197
Window.Signs.reject197_183_checked
Window.Signs.line7_0
Window.Signs.prime3137
Window.Signs.reject3137_1613_checked
Window.Signs.line7_1
Window.Signs.cutoff7
Window.Signs.prime3631
Window.Signs.reject3631_2102_checked
Window.Signs.line11_0
Window.Signs.cutoff11
Window.Signs.prime35153
Window.Signs.reject35153_35152_checked
Window.Signs.line13_0
Window.Signs.cutoff13
Window.Signs.reject573371_563303_checked
Window.Signs.prime573371
Window.Signs.line8191_0
Window.Signs.cutoff8191
Window.Signs.enough
Window.Signs.small_cases
Window.Signs.first_only
Window.Signs.plain
Window.Signs.PowerHit.paid
Window.Signs.includes_prime
Window.Signs.first
Window.Signs.ending
Window.Signs.signature
Window.Signs.reserved
Window.Signs.no_second
Window.Signs.remaining
Window.Signs.read_one
Window.Signs.identifies
Window.Signs.count_all
Window.Signs.exact_bit_cost
Window.Signs.spells
Window.Signs.ties
Window.Signs.missing
Window.Signs.extra
Window.Signs.ties_possible
Window.Signs.sharp
Window.Signs.identifies_odd
Window.Signs.five
Window.Signs.fewer
Window.Signs.minimum""".split()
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
 "CommonRow": "claim-window-center/CommonRow.lean",
 "ShortMiddle": "claim-window-center/ShortMiddle.lean",
 "UniformGap": "claim-window-center/UniformGap.lean",
 "BothParities": "claim-window-inside/BothParities.lean",
 "InsidePrime": "claim-window-inside/InsidePrime.lean",
 "PrimeSeat": "claim-window-inside/PrimeSeat.lean",
 "ChosenDigits": "claim-window-inside/ChosenDigits.lean",
 "EveryPrice": "claim-window-inside/EveryPrice.lean",
 "TwoAnchors": "claim-window-inside/TwoAnchors.lean",
 "OneResidue": "claim-window-inside/OneResidue.lean",
 "Consecutive": "claim-window-inside/Consecutive.lean",
 "LiftBound": "claim-window-sixteen/LiftBound.lean",
 "Table16": "claim-window-sixteen/Table16.lean",
 "FewLeft": "claim-window-inside/FewLeft.lean",
 "TwoTables": "claim-window-inside/TwoTables.lean",
 "Heights": "claim-window-finite/Heights.lean",
 "Reduction": "claim-window-finite/Reduction.lean",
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
 "DoubleLog": "claim-window-ladders/DoubleLog.lean",
 "Scan": "claim-window-two-readings/Scan.lean",
 "Tighter": "claim-window-odd-blocks/Tighter.lean",
 "FindAll": "claim-window-two-readings/FindAll.lean",
 "Bands": "claim-window-two-readings/Bands.lean",
 "Last0": "claim-window-two-readings/Last0.lean",
 "Last1": "claim-window-two-readings/Last1.lean",
 "Last2": "claim-window-two-readings/Last2.lean",
 "Last3": "claim-window-two-readings/Last3.lean",
 "MillionBits": "claim-window-two-readings/MillionBits.lean",
 "BandsLive": "claim-window-ladders/BandsLive.lean",
 "ShortList": "claim-window-ladders/ShortList.lean",
 "HighGate": "claim-window-two-readings/HighGate.lean",
 "Orchard18": "claim-window-ladders/Orchard18.lean",
 "CheckGroup0": "claim-window-ladders/CheckGroup0.lean",
 "CheckGroup1": "claim-window-ladders/CheckGroup1.lean",
 "CheckGroup2": "claim-window-ladders/CheckGroup2.lean",
 "Sieve18": "claim-window-ladders/Sieve18.lean",
 "BothEven": "claim-window-slots/BothEven.lean",
 "GlobalCount": "claim-window-slots/GlobalCount.lean",
 "NextEven": "claim-window-slots/NextEven.lean",
 "DeepTwenty": "claim-window-slots/DeepTwenty.lean",
 "Halved": "claim-window-slots/Halved.lean",
 "Names": "claim-window-slots/Names.lean",
 "JustOne": "claim-window-inside/JustOne.lean"
}
MODULES=list(PRIOR)+"ShiftLaw LocalSign TenReadings TwoChoices Survivors AllSigns SevenCases SecondDigit ShortTable FiveBases ListEquation NoRoot Repeated Base2 Base3 Base5 Base7 Base11 Base13 Hardest Base8191 Together OneEnding ReadingPrice FiveLamps SignAudit".split()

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


def verify(skip_export=False,controls=False):
    modules,names,pinfile=MODULES,NAMES,"pins.json"
    files=json.loads((ROOT/pinfile).read_bytes())
    need(files==pins(modules),"Changed source bytes")
    print("Matched",len(files),"source files",flush=True)
    with tempfile.TemporaryDirectory(prefix="signs-") as tmp:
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
            if m=="SignAudit":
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
        proof=d/"signs.ndjson"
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
