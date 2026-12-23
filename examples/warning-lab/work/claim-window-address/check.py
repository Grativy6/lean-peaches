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
NAMES="""Window.Address.below
Window.Address.obs_iff
Window.Address.crop
Window.Address.read_iff
Window.Address.compare
Window.Address.slope
Window.Address.odd_difference
Window.Address.odd_all
Window.Address.resolves18
Window.Address.pad
Window.Address.row_eq
Window.Address.test_iff
Window.Address.difference
Window.Address.from_test
Window.Address.grid16
Window.Address.grid20
Window.Address.resolves16
Window.Address.resolves20
Window.Address.divide_iff
Window.Address.together
Window.Address.periodic
Window.Address.bijective
Window.Address.original
Window.Address.required
Window.Address.shorter
Window.Address.choice
Window.Address.works
Window.Address.decode
Window.Address.exact_bits
Window.Address.fixed_count
Window.Address.in_table
Window.Address.branch_read
Window.Address.t16
Window.Address.t20
Window.Address.size16
Window.Address.size20
Window.Address.reduce16
Window.Address.reduce20
Window.Address.slow_change
Window.Address.twice_stride
Window.Address.telescope
Window.Address.doubled
Window.Address.either_step
Window.Address.advance
Window.Address.clip
Window.Address.descend
Window.Address.digit_address
Window.Address.keep_going
Window.Address.arbitrarily_large
Window.Address.any_precision
Window.Address.decoder_clear
Window.Address.increases
Window.Address.continuation
Window.Address.period_ceiling
Window.Address.ceiling_fails
Window.Address.regular_iff
Window.Address.r8
Window.Address.r10
Window.Address.r13
Window.Address.r20
Window.Address.pair16
Window.Address.pair20
Window.Address.slow20
Window.Address.missing16
Window.Address.missing20
Window.Address.shortage
Window.Address.last16
Window.Address.last20
Window.Address.read_more
Window.Address.limits16
Window.Address.limits20
Window.Address.limits_odd
Window.Address.finite_iff
Window.Address.sharp_of_finite
Window.Address.sharp_step
Window.Address.stable
Window.Address.borderline
Window.Address.lift16
Window.Address.lift18
Window.Address.lift20
Window.Address.slow18
Window.Address.linked20
Window.Address.simple16
Window.Address.near18
Window.Address.near20
Window.Address.reflect_forward
Window.Address.refine_ordered
Window.Address.extra_bit
Window.Address.extend
Window.Address.attainable
Window.Address.next_address
Window.Address.equal_outputs
Window.Address.decide_depth
Window.Address.try_iff
Window.Address.some_passes
Window.Address.step_ok
Window.Address.dig_ok
Window.Address.combine_ok
Window.Address.depths16
Window.Address.depths18
Window.Address.depths20
Window.Address.resolution16
Window.Address.resolution18
Window.Address.resolution20
Window.Address.checkpoints
Window.Address.any_failures
Window.Address.survives
Window.Address.eighteen_entries
Window.Address.full
Window.Address.small
Window.Address.parity
Window.Address.nine
Window.Address.seven
Window.Address.one
Window.Address.fewer
Window.Address.same_forever
Window.Address.twin16
Window.Address.twin16'
Window.Address.twin20
Window.Address.twin18at0
Window.Address.twin18at1
Window.Address.twin18at2
Window.Address.twin18at3
Window.Address.twin18at4
Window.Address.twin18at7
Window.Address.at_zero
Window.Address.ladder
Window.Address.at_start
Window.Address.using_table
Window.Address.stairs16
Window.Address.lower18
Window.Address.stairs18
Window.Address.stairs20
Window.Address.run16
Window.Address.run18
Window.Address.run20
Window.Address.first_jump
Window.Address.no_trade
Window.Address.digits
Window.Address.real_hit
Window.Address.depth_min
Window.Address.budget
Window.Address.paid16
Window.Address.paid18
Window.Address.paid20
Window.Address.any_paid
Window.Address.recover16
Window.Address.recover18
Window.Address.recover20
Window.Address.monotone_limit
Window.Address.enough
Window.Address.complete16
Window.Address.complete18
Window.Address.complete20
Window.Address.exact_candidate
Window.Address.realizes
Window.Address.pack_iff
Window.Address.trim_word
Window.Address.covered16
Window.Address.distinct16
Window.Address.list16
Window.Address.possible16
Window.Address.price16
Window.Address.covered18
Window.Address.distinct18
Window.Address.list18
Window.Address.possible18
Window.Address.price18
Window.Address.covered20
Window.Address.distinct20
Window.Address.list20
Window.Address.possible20
Window.Address.price20
Window.Address.sets
Window.Address.row_upper
Window.Address.faster16
Window.Address.faster18
Window.Address.faster20
Window.Address.length_tags
Window.Address.tag_of_late
Window.Address.distance
Window.Address.spacing
Window.Address.block_le
Window.Address.live_late
Window.Address.within
Window.Address.block_bound""".split()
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
    "OddMultiple": "claim-window-thirteen/OddMultiple.lean",
    "OddRows": "claim-window-thirteen/OddRows.lean",
    "Pulse": "claim-window-sixteen/Pulse.lean",
    "Column": "claim-window-sixteen/Column.lean",
    "Period": "claim-window-sixteen/Period.lean",
    "Inverse": "claim-window-sixteen/Inverse.lean",
    "Resume": "claim-window-sixteen/Resume.lean",
    "Handoff": "claim-window-sixteen/Handoff.lean",
    "Gap": "claim-window-sixteen/Gap.lean",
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
    "Content": "claim-window-scale/Content.lean"
}
MODULES=list(PRIOR)+"Coordinates OddAddress Translated Certified Packing DecodeRow Gate PriceTables Continue LongLife ArbitraryTail Badges SharpLimits LiftingRule CertifiedSlopes KeepReading Resolution ReadFurther Thresholds MiddleTable Twin Stairs Readings RootWord PaidWords FullReturn Alphabet List16 List18 List20 FastDepth SameWord AddressAudit".split()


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
    with tempfile.TemporaryDirectory(prefix="address-") as tmp:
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
            if m=="AddressAudit":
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
        proof=d/"address.ndjson"
        with proof.open("xb") as out:
            subprocess.run(["leanexport","AddressAudit","--",*NAMES],env=env,cwd=d,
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
