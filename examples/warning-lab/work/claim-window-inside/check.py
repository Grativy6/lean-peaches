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
NAMES="""Window.Inside.seat
Window.Inside.more
Window.Inside.paired
Window.Inside.fee_pos
Window.Inside.must
Window.Inside.accepts
Window.Inside.affine
Window.Inside.at_hit
Window.Inside.digits
Window.Inside.read_count
Window.Inside.erased
Window.Inside.divide
Window.Inside.inside
Window.Inside.grow_fee
Window.Inside.power_seat
Window.Inside.first_seat
Window.Inside.single
Window.Inside.room
Window.Inside.local_start
Window.Inside.local_copy
Window.Inside.positive_window
Window.Inside.at_every_prime
Window.Inside.visible
Window.Inside.per_row
Window.Inside.certificate
Window.Inside.repeats_iff
Window.Inside.within
Window.Inside.all_prices
Window.Inside.any_row
Window.Inside.fixed_tail
Window.Inside.same_base
Window.Inside.odd_base
Window.Inside.even_fee
Window.Inside.odd_fee
Window.Inside.shift_only
Window.Inside.raw_row
Window.Inside.neighbors
Window.Inside.constants
Window.Inside.all_sixteen
Window.Inside.one_odd
Window.Inside.one_even
Window.Inside.two_observers
Window.Inside.one_period
Window.Inside.together
Window.Inside.joint33
Window.Inside.clock
Window.Inside.clock_iff
Window.Inside.passes
Window.Inside.mismatch
Window.Inside.charge_spec
Window.Inside.price_eq
Window.Inside.range_iff
Window.Inside.fee16_first
Window.Inside.forty
Window.Inside.price_example
Window.Inside.pow_returns
Window.Inside.by_itself
Window.Inside.Stem.positive
Window.Inside.Stem.odd
Window.Inside.prime_returns
Window.Inside.divisor_returns
Window.Inside.prime_eight
Window.Inside.divisor_eight
Window.Inside.frobenius
Window.Inside.Stem.starts
Window.Inside.row_digit
Window.Inside.pieces
Window.Inside.small_anchor
Window.Inside.Split.adjacent
Window.Inside.Split.echo
Window.Inside.reduction
Window.Inside.short_or_one
Window.Inside.adjacent_table
Window.Inside.twenty_rows
Window.Inside.break_up
Window.Inside.short_list
Window.Inside.turn
Window.Inside.test
Window.Inside.first_fails
Window.Inside.second_fails
Window.Inside.forced
Window.Inside.no_halfway
Window.Inside.long_enough
Window.Inside.primary
Window.Inside.frame
Window.Inside.attributes
Window.Inside.one_slot
Window.Inside.at_most_one
Window.Inside.same_low
Window.Inside.composite
Window.Inside.large_options
Window.Inside.large_fact
Window.Inside.two_slots
Window.Inside.prime_included""".split()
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
 "DoubleLog": "claim-window-ladders/DoubleLog.lean",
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
 "Names": "claim-window-slots/Names.lean"
}
MODULES=list(PRIOR)+"BothParities InsidePrime PrimeSeat ChosenDigits EveryPrice TwoAnchors TopThird NinetyNine PriceWitness OneResidue Consecutive FewLeft TwoTables JustOne TwoSlots InsideAudit".split()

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
    with tempfile.TemporaryDirectory(prefix="inside-prime-") as tmp:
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
            if m=="InsideAudit":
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
        proof=d/"inside-prime.ndjson"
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
