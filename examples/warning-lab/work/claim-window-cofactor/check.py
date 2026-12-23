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
NAMES="""Window.Cofactor.product_eq
Window.Cofactor.positive
Window.Cofactor.separate
Window.Cofactor.prime_factor
Window.Cofactor.same
Window.Cofactor.remainder
Window.Cofactor.free_of
Window.Cofactor.lcm_pos
Window.Cofactor.rest_pos
Window.Cofactor.cap_pos
Window.Cofactor.raw
Window.Cofactor.At.small
Window.Cofactor.At.congr
Window.Cofactor.At.local_test
Window.Cofactor.probe
Window.Cofactor.any_test
Window.Cofactor.unique
Window.Cofactor.divisibility
Window.Cofactor.at_prime
Window.Cofactor.probe_iff
Window.Cofactor.unlimited
Window.Cofactor.descent
Window.Cofactor.exception_size
Window.Cofactor.first_later
Window.Cofactor.jump_gap
Window.Cofactor.pair_of
Window.Cofactor.Pair.left
Window.Cofactor.Pair.right
Window.Cofactor.Pair.coprime
Window.Cofactor.Pair.both
Window.Cofactor.Pair.offset
Window.Cofactor.Pair.credit
Window.Cofactor.Pair.equal
Window.Cofactor.Pair.small
Window.Cofactor.Pair.bound
Window.Cofactor.Pair.past
Window.Cofactor.prepared
Window.Cofactor.eight
Window.Cofactor.decodeEight
Window.Cofactor.eight_cost
Window.Cofactor.permits
Window.Cofactor.same_eight
Window.Cofactor.clean
Window.Cofactor.factors
Window.Cofactor.coded
Window.Cofactor.even_kind
Window.Cofactor.learn
Window.Cofactor.few
Window.Cofactor.belongs
Window.Cofactor.part_spec
Window.Cofactor.both
Window.Cofactor.proof0
Window.Cofactor.proof1
Window.Cofactor.proof2
Window.Cofactor.proof3
Window.Cofactor.proof4
Window.Cofactor.proof5
Window.Cofactor.proof6
Window.Cofactor.proof7
Window.Cofactor.proof8
Window.Cofactor.proof9
Window.Cofactor.proof10
Window.Cofactor.proof11
Window.Cofactor.proof12
Window.Cofactor.proof13
Window.Cofactor.proof14
Window.Cofactor.covered
Window.Cofactor.captured
Window.Cofactor.small_list
Window.Cofactor.to_120
Window.Cofactor.same_class
Window.Cofactor.line
Window.Cofactor.exclude
Window.Cofactor.first_step
Window.Cofactor.modPrime37
Window.Cofactor.reject37_36_checked
Window.Cofactor.next2_3_0
Window.Cofactor.omit2_3
Window.Cofactor.modPrime401
Window.Cofactor.reject401_20_checked
Window.Cofactor.next2_5_0
Window.Cofactor.omit2_5
Window.Cofactor.modPrime115249
Window.Cofactor.reject115249_57919_checked
Window.Cofactor.next2_7_0
Window.Cofactor.omit2_7
Window.Cofactor.modPrime15973
Window.Cofactor.reject15973_15972_checked
Window.Cofactor.next2_11_0
Window.Cofactor.omit2_11
Window.Cofactor.modPrime79
Window.Cofactor.reject79_23_checked
Window.Cofactor.next2_13_0
Window.Cofactor.omit2_13
Window.Cofactor.modPrime953
Window.Cofactor.reject953_952_checked
Window.Cofactor.next2_17_0
Window.Cofactor.omit2_17
Window.Cofactor.modPrime277
Window.Cofactor.reject277_276_checked
Window.Cofactor.next2_23_0
Window.Cofactor.omit2_23
Window.Cofactor.modPrime13457
Window.Cofactor.reject13457_116_checked
Window.Cofactor.next2_29_0
Window.Cofactor.omit2_29
Window.Cofactor.modPrime373
Window.Cofactor.reject373_285_checked
Window.Cofactor.next2_31_0
Window.Cofactor.omit2_31
Window.Cofactor.modPrime821
Window.Cofactor.reject821_660_checked
Window.Cofactor.next2_41_0
Window.Cofactor.omit2_41
Window.Cofactor.modPrime173
Window.Cofactor.reject173_172_checked
Window.Cofactor.next2_43_0
Window.Cofactor.omit2_43
Window.Cofactor.modPrime293
Window.Cofactor.reject293_292_checked
Window.Cofactor.next2_73_0
Window.Cofactor.omit2_73
Window.Cofactor.modPrime3739
Window.Cofactor.reject3739_694_checked
Window.Cofactor.next2_89_0
Window.Cofactor.reject37_28_checked
Window.Cofactor.next2_89_1
Window.Cofactor.omit2_89
Window.Cofactor.modPrime509
Window.Cofactor.reject509_508_checked
Window.Cofactor.next2_127_0
Window.Cofactor.omit2_127
Window.Cofactor.modPrime14737
Window.Cofactor.reject14737_10396_checked
Window.Cofactor.next2_307_0
Window.Cofactor.omit2_307
Window.Cofactor.modPrime6467249
Window.Cofactor.reject6467249_2263410_checked
Window.Cofactor.next2_5693_0
Window.Cofactor.omit2_5693
Window.Cofactor.modPrime589753
Window.Cofactor.reject589753_287908_checked
Window.Cofactor.next2_8191_0
Window.Cofactor.omit2_8191
Window.Cofactor.modPrime6337
Window.Cofactor.reject6337_1512_checked
Window.Cofactor.next3_2_0
Window.Cofactor.reject6337_4824_checked
Window.Cofactor.next3_2_1
Window.Cofactor.omit3_2
Window.Cofactor.modPrime2251
Window.Cofactor.reject2251_2250_checked
Window.Cofactor.next3_5_0
Window.Cofactor.omit3_5
Window.Cofactor.modPrime883
Window.Cofactor.reject883_546_checked
Window.Cofactor.next3_7_0
Window.Cofactor.omit3_7
Window.Cofactor.modPrime67
Window.Cofactor.reject67_66_checked
Window.Cofactor.next3_11_0
Window.Cofactor.omit3_11
Window.Cofactor.modPrime53
Window.Cofactor.reject53_23_checked
Window.Cofactor.next3_13_0
Window.Cofactor.omit3_13
Window.Cofactor.modPrime307
Window.Cofactor.reject307_306_checked
Window.Cofactor.next3_17_0
Window.Cofactor.omit3_17
Window.Cofactor.modPrime10627
Window.Cofactor.reject10627_4555_checked
Window.Cofactor.next3_23_0
Window.Cofactor.omit3_23
Window.Cofactor.modPrime17299
Window.Cofactor.reject17299_11577_checked
Window.Cofactor.next3_31_0
Window.Cofactor.omit3_31
Window.Cofactor.reject3739_3738_checked
Window.Cofactor.next3_89_0
Window.Cofactor.omit3_89
Window.Cofactor.clean2
Window.Cofactor.clean3
Window.Cofactor.regular
Window.Cofactor.Tracks.paid
Window.Cofactor.Tracks.ordinary
Window.Cofactor.one
Window.Cofactor.regular_test
Window.Cofactor.locate
Window.Cofactor.combine
Window.Cofactor.twice
Window.Cofactor.triple
Window.Cofactor.Later.paid
Window.Cofactor.Later.endings
Window.Cofactor.label
Window.Cofactor.envelope
Window.Cofactor.cheaper
Window.Cofactor.convenient
Window.Cofactor.force
Window.Cofactor.far_read
Window.Cofactor.half_cover
Window.Cofactor.test0
Window.Cofactor.test1
Window.Cofactor.test2
Window.Cofactor.test3
Window.Cofactor.test4
Window.Cofactor.test5
Window.Cofactor.test6
Window.Cofactor.test7
Window.Cofactor.test8
Window.Cofactor.measured
Window.Cofactor.return33
Window.Cofactor.before_height
Window.Cofactor.long_gap
Window.Cofactor.if_short
Window.Cofactor.ticket
Window.Cofactor.collision
Window.Cofactor.early
Window.Cofactor.exactly_when
Window.Cofactor.branch
Window.Cofactor.member
Window.Cofactor.cover
Window.Cofactor.inject
Window.Cofactor.totals
Window.Cofactor.three_fixed
Window.Cofactor.two_steps
Window.Cofactor.no_early
Window.Cofactor.tied
Window.Cofactor.price
Window.Cofactor.copy_digit
Window.Cofactor.copy_steps
Window.Cofactor.changing
Window.Cofactor.earliest
Window.Cofactor.extra_depth
Window.Cofactor.all_three
Window.Cofactor.record
Window.Cofactor.identifies_all
Window.Cofactor.interval
Window.Cofactor.explicit_gap
Window.Cofactor.determine
Window.Cofactor.counts
Window.Cofactor.local_reader""".split()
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
 "ListEquation": "claim-window-signs/ListEquation.lean",
 "NoRoot": "claim-window-signs/NoRoot.lean",
 "Repeated": "claim-window-signs/Repeated.lean",
 "ShiftLaw": "claim-window-signs/ShiftLaw.lean",
 "LocalSign": "claim-window-signs/LocalSign.lean",
 "Table16": "claim-window-sixteen/Table16.lean",
 "TenReadings": "claim-window-signs/TenReadings.lean",
 "TwoChoices": "claim-window-signs/TwoChoices.lean",
 "Survivors": "claim-window-signs/Survivors.lean",
 "Base2": "claim-window-signs/Base2.lean",
 "Base3": "claim-window-signs/Base3.lean",
 "FewLeft": "claim-window-inside/FewLeft.lean",
 "TwoTables": "claim-window-inside/TwoTables.lean",
 "Heights": "claim-window-finite/Heights.lean",
 "Reduction": "claim-window-finite/Reduction.lean",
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
 "JustOne": "claim-window-inside/JustOne.lean",
 "AllSigns": "claim-window-signs/AllSigns.lean",
 "SevenCases": "claim-window-signs/SevenCases.lean",
 "SecondDigit": "claim-window-signs/SecondDigit.lean",
 "ShortTable": "claim-window-signs/ShortTable.lean",
 "FiveBases": "claim-window-signs/FiveBases.lean",
 "Base5": "claim-window-signs/Base5.lean",
 "Base7": "claim-window-signs/Base7.lean",
 "Base11": "claim-window-signs/Base11.lean",
 "Base13": "claim-window-signs/Base13.lean",
 "Hardest": "claim-window-signs/Hardest.lean",
 "Base8191": "claim-window-signs/Base8191.lean",
 "Together": "claim-window-signs/Together.lean",
 "OneEnding": "claim-window-signs/OneEnding.lean",
 "ReadingPrice": "claim-window-signs/ReadingPrice.lean"
}
MODULES=list(PRIOR)+"PrimePart Anchor Descent Adjacent OtherEight Stamp SmallScreen CheckBoth Exceptions MixedCycle Family2Part1 Family2Part2 Family2Part3 Family2Part4 Family3Part1 Family3Part2 Ordinary Landings WindowBound HalfwayAgain FourDoors QuestionOrder WholeRange CofactorAudit".split()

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
    with tempfile.TemporaryDirectory(prefix="cofactor-") as tmp:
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
            if m=="CofactorAudit":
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
        proof=d/"cofactor.ndjson"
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
