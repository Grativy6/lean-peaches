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
NAMES="""Window.Beyond.totient_multiple
Window.Beyond.get_slice
Window.Beyond.block_fee
Window.Beyond.before_power
Window.Beyond.wheel_ok
Window.Beyond.sparse
Window.Beyond.wheel_price
Window.Beyond.one_band
Window.Beyond.harmonic_band
Window.Beyond.compressed_band
Window.Beyond.middle_cost
Window.Beyond.few_repetitions
Window.Beyond.two_cuts
Window.Beyond.split_bound
Window.Beyond.at_most_one
Window.Beyond.down
Window.Beyond.shape
Window.Beyond.small_fall
Window.Beyond.move_cost
Window.Beyond.balance
Window.Beyond.unique_motion
Window.Beyond.small_steps
Window.Beyond.spaced
Window.Beyond.packing
Window.Beyond.lower_half
Window.Beyond.narrow_spec
Window.Beyond.large_pairs
Window.Beyond.small_pairs
Window.Beyond.short_sum
Window.Beyond.district
Window.Beyond.Budget.first
Window.Beyond.Budget.short_quotients
Window.Beyond.Budget.long_quotients
Window.Beyond.Budget.middle
Window.Beyond.Budget.has_height
Window.Beyond.Budget.long_cost
Window.Beyond.repeat_limit
Window.Beyond.Budget.coefficient
Window.Beyond.Budget.escape
Window.Beyond.Budget.cross
Window.Beyond.span_ok
Window.Beyond.setup
Window.Beyond.enough
Window.Beyond.high_row
Window.Beyond.high_width
Window.Beyond.escape_square
Window.Beyond.every_multiple
Window.Beyond.large_limit
Window.Beyond.binomial
Window.Beyond.beyond
Window.Beyond.finite_exceptions
Window.Beyond.one_objection
Window.Beyond.Filtering.one_mobius
Window.Beyond.Filtering.inv_square
Window.Beyond.Filtering.twice
Window.Beyond.Filtering.compare_mass
Window.Beyond.Filtering.reciprocal_lower
Window.Beyond.Filtering.reciprocal_upper
Window.Beyond.Filtering.funded
Window.Beyond.Filtering.first_weight
Window.Beyond.Filtering.on_prime
Window.Beyond.Filtering.cancel
Window.Beyond.Filtering.collapse
Window.Beyond.Filtering.compressed
Window.Beyond.Filtering.common
Window.Beyond.Filtering.expand_term
Window.Beyond.Filtering.diagonal
Window.Beyond.Filtering.main_bound
Window.Beyond.Filtering.multiples
Window.Beyond.Filtering.size_one
Window.Beyond.Filtering.cost
Window.Beyond.Filtering.enough_width
Window.Beyond.Filtering.fee_limit
Window.Beyond.Filtering.interval_count
Window.Beyond.Filtering.discrepancy
Window.Beyond.Filtering.pair_error
Window.Beyond.Filtering.piece
Window.Beyond.Filtering.square_sum
Window.Beyond.Filtering.total
Window.Beyond.Filtering.local_sieve
Window.Beyond.short_price
Window.Beyond.span_exact
Window.Beyond.reserve_limit
Window.Beyond.slopes_small
Window.Beyond.time_ready
Window.Beyond.scale_ready
Window.Beyond.clock_scale
Window.Beyond.cube
Window.Beyond.moving
Window.Beyond.by_allowance
Window.Beyond.closed_band
Window.Beyond.binomial_band_scaled
Window.Beyond.scale_up
Window.Beyond.from_ratio
Window.Beyond.bracket
Window.Beyond.growing_rate
Window.Beyond.long_rate
Window.Beyond.every_row
Window.Beyond.row_test
Window.Beyond.enough_levels
Window.Beyond.scale_at
Window.Beyond.given_multiple
Window.Beyond.given_power
Window.Beyond.finite_test
Window.Beyond.seventeen_square""".split()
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
 "ForcedCycle": "claim-window-factor-gap/ForcedCycle.lean",
 "Spacing": "claim-window-factor-gap/Spacing.lean",
 "IntervalPairs": "claim-window-factor-gap/IntervalPairs.lean",
 "Lanes": "claim-window-factor-gap/Lanes.lean",
 "Counts": "claim-window-factor-gap/Counts.lean",
 "PrimeCost": "claim-window-factor-gap/PrimeCost.lean",
 "DivisorCount": "claim-window-factor-gap/DivisorCount.lean",
 "DepthScale": "claim-window-factor-gap/DepthScale.lean",
 "Needed": "claim-window-factor-gap/Needed.lean",
 "GapMeter": "claim-window-factor-gap/GapMeter.lean",
 "QuarterCut": "claim-window-factor-gap/QuarterCut.lean",
 "LongRows": "claim-window-factor-gap/LongRows.lean",
 "StretchBinom": "claim-window-factor-gap/StretchBinom.lean",
 "ShortBudget": "claim-window-factor-gap/ShortBudget.lean",
 "QuadraticGap": "claim-window-factor-gap/QuadraticGap.lean"
}
MODULES=list(PRIOR)+"SparsePanel MiddleBand FactorSplit DivisorMotion Packing ShortDivisors ThinInterval Scales LatePrice Escape BeyondSquare BeyondAudit SquareMass DyadicMass DivisorWeights MainTerm WeightCost IntervalCost SquareAverage LogPanel MovingScale Rate FixedTarget ScaleAudit".split()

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
    with tempfile.TemporaryDirectory(prefix="beyond-squares-") as tmp:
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
            if m in ("BeyondAudit","ScaleAudit"):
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
        proof=d/"beyond-squares.ndjson"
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
