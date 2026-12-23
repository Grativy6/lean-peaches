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
NAMES="""Window.PowerGap.one_bin
Window.PowerGap.close_pair
Window.PowerGap.raw
Window.PowerGap.reduced
Window.PowerGap.steps
Window.PowerGap.lattice
Window.PowerGap.squeezed
Window.PowerGap.rem_range
Window.PowerGap.bias_limit
Window.PowerGap.tangent_error
Window.PowerGap.curvature_error
Window.PowerGap.chunk
Window.PowerGap.loss_add
Window.PowerGap.step_cost
Window.PowerGap.sweep
Window.PowerGap.window
Window.PowerGap.squeeze
Window.PowerGap.per_slope
Window.PowerGap.rare_count
Window.PowerGap.combined
Window.PowerGap.blocks_eq
Window.PowerGap.ideal_dyadic
Window.PowerGap.one_error
Window.PowerGap.pooled_error
Window.PowerGap.slice_score
Window.PowerGap.collect
Window.PowerGap.sum_square_tail
Window.PowerGap.ends
Window.PowerGap.match_pairs
Window.PowerGap.opposites
Window.PowerGap.harmonic_block
Window.PowerGap.more_mass
Window.PowerGap.width_bound
Window.PowerGap.booking
Window.PowerGap.one_price
Window.PowerGap.total_cost
Window.PowerGap.affordable
Window.PowerGap.one_cluster
Window.PowerGap.priced_family
Window.PowerGap.middle_quote
Window.PowerGap.Extent.fits
Window.PowerGap.enough_money
Window.PowerGap.ample
Window.PowerGap.ratio
Window.PowerGap.window_size
Window.PowerGap.weight_size
Window.PowerGap.bit_ceiling
Window.PowerGap.Run.large
Window.PowerGap.Run.scale
Window.PowerGap.Run.bit_length
Window.PowerGap.Run.cut
Window.PowerGap.first_room
Window.PowerGap.Run.frame
Window.PowerGap.Run.extent
Window.PowerGap.Run.clocked
Window.PowerGap.Run.middle
Window.PowerGap.exact_allowance
Window.PowerGap.Run.spare
Window.PowerGap.Run.outside
Window.PowerGap.Run.billable
Window.PowerGap.above_cube
Window.PowerGap.small_factors
Window.PowerGap.once_only
Window.PowerGap.cap
Window.PowerGap.Run.repeat_bound
Window.PowerGap.Run.toll_bound
Window.PowerGap.Run.pressure
Window.PowerGap.Run.impossible
Window.PowerGap.bracket_window
Window.PowerGap.clock_threshold
Window.PowerGap.witness
Window.PowerGap.at_scale
Window.PowerGap.fixed_window
Window.PowerGap.big_multiplier
Window.PowerGap.seventeen_again
Window.PowerGap.Outruns.weaker
Window.PowerGap.power_from_scale
Window.PowerGap.power_main
Window.PowerGap.earlier
Window.PowerGap.power_long
Window.PowerGap.power_all
Window.PowerGap.either_price
Window.PowerGap.binomial_price
Window.PowerGap.width_iff
Window.PowerGap.binomial_window
Window.PowerGap.binomial_multiple
Window.PowerGap.finite_rectangle
Window.PowerGap.classify
Window.PowerGap.first_crossing
Window.PowerGap.seventeen_at_boundary""".split()
ALLOWED={"propext","Classical.choice","Quot.sound"}
PRIOR={
 "SquareMass": "claim-window-beyond-squares/SquareMass.lean",
 "DyadicMass": "claim-window-beyond-squares/DyadicMass.lean",
 "DivisorWeights": "claim-window-beyond-squares/DivisorWeights.lean",
 "MainTerm": "claim-window-beyond-squares/MainTerm.lean",
 "WeightCost": "claim-window-beyond-squares/WeightCost.lean",
 "IntervalCost": "claim-window-beyond-squares/IntervalCost.lean",
 "SquareAverage": "claim-window-beyond-squares/SquareAverage.lean",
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
 "Escape": "claim-window-beyond-squares/Escape.lean",
 "BeyondSquare": "claim-window-beyond-squares/BeyondSquare.lean",
 "BeyondAudit": "claim-window-beyond-squares/BeyondAudit.lean",
 "LogPanel": "claim-window-beyond-squares/LogPanel.lean",
 "MovingScale": "claim-window-beyond-squares/MovingScale.lean",
 "Rate": "claim-window-beyond-squares/Rate.lean",
 "FixedTarget": "claim-window-beyond-squares/FixedTarget.lean"
}
MODULES=list(PRIOR)+"GridSlope Separated OneBlock Sweep RareStarts Rounding Pooled StrongerMass PriceTag SieveCost MiddlePrice Powers ScalePlan RowsAtScale FinalBand ChargeOnce Unsustainable PowerEscape PowerLaw TestWindow PowerAudit".split()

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
    with tempfile.TemporaryDirectory(prefix="power-gap-") as tmp:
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
            if m=="PowerAudit":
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
        proof=d/"power-gap.ndjson"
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
