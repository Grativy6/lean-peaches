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
NAMES="""Window.Slots.around_coeff
Window.Slots.around_mul
Window.Slots.around_const
Window.Slots.wr_around
Window.Slots.count_bill
Window.Slots.order_at
Window.Slots.charge
Window.Slots.many
Window.Slots.extra
Window.Slots.flat
Window.Slots.wr_order
Window.Slots.miss_one
Window.Slots.forced_order
Window.Slots.wr_ne
Window.Slots.witness
Window.Slots.arbitrarily
Window.Slots.branch_root
Window.Slots.roots_of_seeds
Window.Slots.stages
Window.Slots.height
Window.Slots.make
Window.Slots.Paid.later
Window.Slots.scale
Window.Slots.bill
Window.Slots.final_cost
Window.Slots.no_far_pair
Window.Slots.at_hit
Window.Slots.matching
Window.Slots.logarithms
Window.Slots.same_prefix
Window.Slots.jump
Window.Slots.triple
Window.Slots.from_search
Window.Slots.order_three
Window.Slots.per_seed
Window.Slots.tail_bound
Window.Slots.total_bound
Window.Slots.census16
Window.Slots.table16
Window.Slots.table18
Window.Slots.pay16
Window.Slots.pay18
Window.Slots.beyond16
Window.Slots.beyond18
Window.Slots.sixteen
Window.Slots.eighteen
Window.Slots.sample_eq
Window.Slots.eval_bound
Window.Slots.sample_cleared
Window.Slots.sample_derivative
Window.Slots.nonzero_row
Window.Slots.factor_value
Window.Slots.sample_factor
Window.Slots.factorial_height
Window.Slots.diff_dvd
Window.Slots.far_larger
Window.Slots.factor_forced
Window.Slots.budget_eq
Window.Slots.more_inputs
Window.Slots.signed_inj
Window.Slots.size_product
Window.Slots.size_pair
Window.Slots.diff_size
Window.Slots.duplicated
Window.Slots.equal_at
Window.Slots.degree_pair
Window.Slots.constant_pair
Window.Slots.pair_inj
Window.Slots.constant
Window.Slots.obstruct
Window.Slots.first_factor
Window.Slots.pure
Window.Slots.forced_prime
Window.Slots.derivative_cert
Window.Slots.visible_derivative
Window.Slots.distinct_roots
Window.Slots.earned_roots
Window.Slots.fee_paid
Window.Slots.ask_pos
Window.Slots.mark
Window.Slots.suffix
Window.Slots.extend
Window.Slots.farther
Window.Slots.funded
Window.Slots.comparison
Window.Slots.uniform
Window.Slots.multiplier_iff
Window.Slots.no_three
Window.Slots.per_suffix
Window.Slots.tail
Window.Slots.half_and_tail
Window.Slots.cover_level
Window.Slots.global_bound
Window.Slots.sixteen_again
Window.Slots.eighteen_again
Window.Slots.actual_costs
Window.Slots.front
Window.Slots.twenty_tree
Window.Slots.twenty_checks
Window.Slots.twenty_band
Window.Slots.twenty
Window.Slots.twenty_deep
Window.Slots.twenty_prefix
Window.Slots.fixed_room
Window.Slots.fixed_pair
Window.Slots.wr_size
Window.Slots.size_room
Window.Slots.big_wr
Window.Slots.one_of_two
Window.Slots.budget_base
Window.Slots.short_pay
Window.Slots.short_bill
Window.Slots.wide_scale
Window.Slots.wide_paid
Window.Slots.wide_bill
Window.Slots.test_value
Window.Slots.one_at_most
Window.Slots.unique_suffix
Window.Slots.later_tail
Window.Slots.one_and_later
Window.Slots.thresholds
Window.Slots.seventeen
Window.Slots.nineteen
Window.Slots.twenty_one
Window.Slots.one_branch
Window.Slots.table20
Window.Slots.identifies
Window.Slots.limited
Window.Slots.low_four
Window.Slots.low_eight18
Window.Slots.low_eight20
Window.Slots.ordinary
Window.Slots.paid_warning
Window.Slots.by_samples
Window.Slots.all_large
Window.Slots.three_lists
Window.Slots.slot16_inj""".split()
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
    "Nonvanishing": "claim-window-finite/Nonvanishing.lean",
    "Neighbours": "claim-window-finite/Neighbours.lean",
    "Heights": "claim-window-finite/Heights.lean",
    "Reduction": "claim-window-finite/Reduction.lean",
    "BoxCollision": "claim-window-finite/BoxCollision.lean",
    "Auxiliary": "claim-window-finite/Auxiliary.lean",
    "Bill": "claim-window-finite/Bill.lean",
    "Divisibility": "claim-window-finite/Divisibility.lean",
    "Scan": "claim-window-two-readings/Scan.lean",
    "Tighter": "claim-window-odd-blocks/Tighter.lean",
    "FindAll": "claim-window-two-readings/FindAll.lean",
    "JumpSize": "claim-window-two-readings/JumpSize.lean",
    "Double": "claim-window-two-readings/Double.lean",
    "Climb": "claim-window-two-readings/Climb.lean",
    "Bands": "claim-window-two-readings/Bands.lean",
    "Last0": "claim-window-two-readings/Last0.lean",
    "Last1": "claim-window-two-readings/Last1.lean",
    "Last2": "claim-window-two-readings/Last2.lean",
    "Last3": "claim-window-two-readings/Last3.lean",
    "MillionBits": "claim-window-two-readings/MillionBits.lean",
    "Seed": "claim-window-ladders/Seed.lean",
    "Extract": "claim-window-ladders/Extract.lean",
    "Collection": "claim-window-ladders/Collection.lean",
    "BandsLive": "claim-window-ladders/BandsLive.lean",
    "ShortList": "claim-window-ladders/ShortList.lean",
    "HighGate": "claim-window-two-readings/HighGate.lean",
    "Orchard18": "claim-window-ladders/Orchard18.lean",
    "CheckGroup0": "claim-window-ladders/CheckGroup0.lean",
    "CheckGroup1": "claim-window-ladders/CheckGroup1.lean",
    "CheckGroup2": "claim-window-ladders/CheckGroup2.lean",
    "Sieve18": "claim-window-ladders/Sieve18.lean",
    "DoubleLog": "claim-window-ladders/DoubleLog.lean"
}
MODULES=list(PRIOR)+"Multiplicity RowZeros BranchRoots Coefficients TwoScales SameEnding CountingSlots BothEven SmallRows AtDepth DifferenceCode SmallCertificate ForcedPrime UnconditionalRoots LongSuffix UniformScale AllAllowances GlobalCount NextEven DeepTwenty FixedPair ShortWitness WideRatio Single Halved Names Totals SlotsAudit".split()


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
    with tempfile.TemporaryDirectory(prefix="slots-") as tmp:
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
            if m=="SlotsAudit":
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
        proof=d/"slots.ndjson"
        with proof.open("xb") as out:
            subprocess.run(["leanexport","SlotsAudit","--",*NAMES],env=env,cwd=d,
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
