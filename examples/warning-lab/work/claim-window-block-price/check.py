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
NAMES="""Window.BlockPrice.carry
Window.BlockPrice.separated
Window.BlockPrice.count_squares
Window.BlockPrice.scale_middle
Window.BlockPrice.actual
Window.BlockPrice.absolute_cap
Window.BlockPrice.Sieve.label_dvd
Window.BlockPrice.Sieve.positive
Window.BlockPrice.Sieve.tower
Window.BlockPrice.Sieve.weight_total
Window.BlockPrice.Sieve.price
Window.BlockPrice.Sieve.total
Window.BlockPrice.Sieve.lower
Window.BlockPrice.Sieve.split
Window.BlockPrice.Sieve.factor_sum
Window.BlockPrice.Sieve.total_number
Window.BlockPrice.Sieve.first_weight
Window.BlockPrice.Sieve.on_prime
Window.BlockPrice.Sieve.compressed
Window.BlockPrice.Sieve.expand_term
Window.BlockPrice.Sieve.diagonal
Window.BlockPrice.Sieve.calibrated
Window.BlockPrice.Sieve.charge_one
Window.BlockPrice.Sieve.cost
Window.BlockPrice.Sieve.room
Window.BlockPrice.Sieve.full
Window.BlockPrice.Sieve.piece
Window.BlockPrice.Sieve.slice_score
Window.BlockPrice.Sieve.collect
Window.BlockPrice.Sieve.one_price
Window.BlockPrice.Sieve.total_cost
Window.BlockPrice.Sieve.affordable
Window.BlockPrice.Sieve.one_cluster
Window.BlockPrice.Sieve.priced_family
Window.BlockPrice.Sieve.middle_quote
Window.BlockPrice.cover
Window.BlockPrice.squeezed_distance
Window.BlockPrice.gap_limited
Window.BlockPrice.all_cost
Window.BlockPrice.total_cost
Window.BlockPrice.full_sweep
Window.BlockPrice.enough
Window.BlockPrice.built
Window.BlockPrice.scale
Window.BlockPrice.third
Window.BlockPrice.tag
Window.BlockPrice.high_enough
Window.BlockPrice.Band.large
Window.BlockPrice.Band.scale_limit
Window.BlockPrice.Band.depth
Window.BlockPrice.Band.height
Window.BlockPrice.Band.cuts
Window.BlockPrice.Band.horizon
Window.BlockPrice.Band.first_room
Window.BlockPrice.Band.last_room
Window.BlockPrice.Band.ceiling
Window.BlockPrice.allowance
Window.BlockPrice.thickness
Window.BlockPrice.numerical
Window.BlockPrice.fixed_cost
Window.BlockPrice.variable_cost
Window.BlockPrice.funded
Window.BlockPrice.fits
Window.BlockPrice.Band.direct
Window.BlockPrice.Band.mid
Window.BlockPrice.farther_apart
Window.BlockPrice.coarser
Window.BlockPrice.steppers
Window.BlockPrice.crowded
Window.BlockPrice.pair_total
Window.BlockPrice.tight_sum
Window.BlockPrice.slimmer
Window.BlockPrice.Band.spare
Window.BlockPrice.Band.cost
Window.BlockPrice.Band.outside
Window.BlockPrice.Band.billable
Window.BlockPrice.Band.repeat_bound
Window.BlockPrice.Band.toll_bound
Window.BlockPrice.Band.pressure
Window.BlockPrice.Band.impossible
Window.BlockPrice.bracket_window
Window.BlockPrice.clock_threshold
Window.BlockPrice.witness
Window.BlockPrice.at_scale
Window.BlockPrice.fixed_window
Window.BlockPrice.big_multiplier
Window.BlockPrice.seventeen
Window.BlockPrice.Outruns.weaker
Window.BlockPrice.power_from_scale
Window.BlockPrice.power_main
Window.BlockPrice.earlier
Window.BlockPrice.power_long
Window.BlockPrice.power_all
Window.BlockPrice.either_price
Window.BlockPrice.binomial_price
Window.BlockPrice.width_iff
Window.BlockPrice.binomial_window
Window.BlockPrice.binomial_multiple
Window.BlockPrice.finite_rectangle
Window.BlockPrice.classify
Window.BlockPrice.first_crossing
Window.BlockPrice.seventeen_at_boundary
Window.BlockPrice.left_mono
Window.BlockPrice.right_mono
Window.BlockPrice.starts
Window.BlockPrice.trace
Window.BlockPrice.minimal
Window.BlockPrice.available
Window.BlockPrice.plan_price
Window.BlockPrice.all_price
Window.BlockPrice.exact_cost
Window.BlockPrice.edges
Window.BlockPrice.where_start
Window.BlockPrice.all_are_blocks
Window.BlockPrice.complete
Window.BlockPrice.unique
Window.BlockPrice.allowed
Window.BlockPrice.stated
Window.BlockPrice.seventeen_or_289
Window.BlockPrice.bits""".split()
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
 "HalfBlock": "claim-window-center/HalfBlock.lean",
 "Ratio": "claim-window-center/Ratio.lean",
 "Tilt": "claim-window-center/Tilt.lean",
 "AfterHalfway": "claim-window-center/AfterHalfway.lean",
 "LargeFactor": "claim-window-factor-gap/LargeFactor.lean",
 "SparsePanel": "claim-window-beyond-squares/SparsePanel.lean",
 "ForcedCycle": "claim-window-factor-gap/ForcedCycle.lean",
 "Spacing": "claim-window-factor-gap/Spacing.lean",
 "IntervalPairs": "claim-window-factor-gap/IntervalPairs.lean",
 "Lanes": "claim-window-factor-gap/Lanes.lean",
 "MiddleBand": "claim-window-beyond-squares/MiddleBand.lean",
 "Counts": "claim-window-factor-gap/Counts.lean",
 "PrimeCost": "claim-window-factor-gap/PrimeCost.lean",
 "FactorSplit": "claim-window-beyond-squares/FactorSplit.lean",
 "DivisorMotion": "claim-window-beyond-squares/DivisorMotion.lean",
 "Packing": "claim-window-beyond-squares/Packing.lean",
 "ShortDivisors": "claim-window-beyond-squares/ShortDivisors.lean",
 "ThinInterval": "claim-window-beyond-squares/ThinInterval.lean",
 "DivisorCount": "claim-window-factor-gap/DivisorCount.lean",
 "DepthScale": "claim-window-factor-gap/DepthScale.lean",
 "Needed": "claim-window-factor-gap/Needed.lean",
 "GapMeter": "claim-window-factor-gap/GapMeter.lean",
 "QuarterCut": "claim-window-factor-gap/QuarterCut.lean",
 "LongRows": "claim-window-factor-gap/LongRows.lean",
 "StretchBinom": "claim-window-factor-gap/StretchBinom.lean",
 "ShortBudget": "claim-window-factor-gap/ShortBudget.lean",
 "QuadraticGap": "claim-window-factor-gap/QuadraticGap.lean",
 "Scales": "claim-window-beyond-squares/Scales.lean",
 "LatePrice": "claim-window-beyond-squares/LatePrice.lean",
 "ChargeOnce": "claim-window-power-gap/ChargeOnce.lean",
 "SquareMass": "claim-window-beyond-squares/SquareMass.lean",
 "DyadicMass": "claim-window-beyond-squares/DyadicMass.lean",
 "StrongerMass": "claim-window-power-gap/StrongerMass.lean",
 "DivisorWeights": "claim-window-beyond-squares/DivisorWeights.lean",
 "MainTerm": "claim-window-beyond-squares/MainTerm.lean",
 "WeightCost": "claim-window-beyond-squares/WeightCost.lean",
 "GridSlope": "claim-window-power-gap/GridSlope.lean",
 "Separated": "claim-window-power-gap/Separated.lean",
 "OneBlock": "claim-window-power-gap/OneBlock.lean",
 "Sweep": "claim-window-power-gap/Sweep.lean",
 "RareStarts": "claim-window-power-gap/RareStarts.lean",
 "Rounding": "claim-window-power-gap/Rounding.lean",
 "IntervalCost": "claim-window-beyond-squares/IntervalCost.lean",
 "SquareAverage": "claim-window-beyond-squares/SquareAverage.lean",
 "Pooled": "claim-window-power-gap/Pooled.lean",
 "PriceTag": "claim-window-power-gap/PriceTag.lean",
 "SieveCost": "claim-window-power-gap/SieveCost.lean",
 "MiddlePrice": "claim-window-power-gap/MiddlePrice.lean",
 "Escape": "claim-window-beyond-squares/Escape.lean",
 "BeyondSquare": "claim-window-beyond-squares/BeyondSquare.lean",
 "BeyondAudit": "claim-window-beyond-squares/BeyondAudit.lean",
 "LogPanel": "claim-window-beyond-squares/LogPanel.lean",
 "MovingScale": "claim-window-beyond-squares/MovingScale.lean",
 "Rate": "claim-window-beyond-squares/Rate.lean",
 "FixedTarget": "claim-window-beyond-squares/FixedTarget.lean"
}
MODULES=list(PRIOR)+"Twice PowerCost SquarefreePrice DivisorRate TotientPanel ActualCost Score Primes WholeBlocks RepeatCost LocalSweep BandSize SieveFrame SweepScale TotalReading StepSpacing CountAgain NewTail FourBills ShortThreshold OneOver42 SmallRecord BlockAudit StartInterval LabelCost SeventeenBlocks LabelAudit".split()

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
    modules,names,pinfile=MODULES,NAMES,"final-pins.json"
    files=json.loads((ROOT/pinfile).read_bytes())
    need(files==pins(modules),"Changed source bytes")
    print("Matched",len(files),"source files",flush=True)
    with tempfile.TemporaryDirectory(prefix="block-price-") as tmp:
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
            if m in ("BlockAudit","LabelAudit"):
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
        proof=d/"block-price.ndjson"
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
    previous=ROOT/"final-replay.json"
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
