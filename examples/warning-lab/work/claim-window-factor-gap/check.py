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
NAMES="""Window.FactorGap.weighted
Window.FactorGap.low_exponent
Window.FactorGap.exponent_fits
Window.FactorGap.one_column
Window.FactorGap.reduce_row
Window.FactorGap.small_remainder
Window.FactorGap.prime_location
Window.FactorGap.Later.of_power
Window.FactorGap.first_seven
Window.FactorGap.downhill
Window.FactorGap.best_factor
Window.FactorGap.small_primes
Window.FactorGap.tau_fifth
Window.FactorGap.available
Window.FactorGap.last_fee
Window.FactorGap.first_cycle
Window.FactorGap.period_dvd
Window.FactorGap.full_cycle
Window.FactorGap.prime_cycle
Window.FactorGap.Later.forced
Window.FactorGap.decode_bound
Window.FactorGap.same_strip
Window.FactorGap.strips
Window.FactorGap.quotient_sum
Window.FactorGap.harmonic
Window.FactorGap.pair_up
Window.FactorGap.sum_tau
Window.FactorGap.remainder_class
Window.FactorGap.capacity
Window.FactorGap.late_rules
Window.FactorGap.one_quotient
Window.FactorGap.charge
Window.FactorGap.charge_bound
Window.FactorGap.short_pos
Window.FactorGap.small_triangle
Window.FactorGap.short_bound
Window.FactorGap.short_charge
Window.FactorGap.repeat_cost
Window.FactorGap.before_cut
Window.FactorGap.prime_cost
Window.FactorGap.obstruction
Window.FactorGap.from_scale
Window.FactorGap.step6
Window.FactorGap.close_size
Window.FactorGap.minimum
Window.FactorGap.distant
Window.FactorGap.use_scale
Window.FactorGap.scale_room
Window.FactorGap.Scale.meter
Window.FactorGap.Scale.screen
Window.FactorGap.enough_places
Window.FactorGap.Scale.wide
Window.FactorGap.Scale.finish
Window.FactorGap.long_budget
Window.FactorGap.pay_long
Window.FactorGap.long_size
Window.FactorGap.stretch
Window.FactorGap.six
Window.FactorGap.short_floor
Window.FactorGap.wide_floor
Window.FactorGap.single_log
Window.FactorGap.short_budget
Window.FactorGap.Scale.local_price
Window.FactorGap.Scale.short
Window.FactorGap.size
Window.FactorGap.alternative
Window.FactorGap.later_long
Window.FactorGap.later_wide
Window.FactorGap.all_rows
Window.FactorGap.binomial_rows
Window.FactorGap.by_row
Window.FactorGap.any_multiple
Window.FactorGap.long_rows
Window.FactorGap.wide_rows
Window.FactorGap.either_size
Window.FactorGap.very_large_example
Window.FactorGap.dissent
Window.FactorGap.fold_power
Window.FactorGap.clock17
Window.FactorGap.clock19
Window.FactorGap.clash
Window.FactorGap.every_323
Window.FactorGap.eleven_zeros
Window.FactorGap.read17
Window.FactorGap.read19
Window.FactorGap.read_pair
Window.FactorGap.answer17
Window.FactorGap.answer19
Window.FactorGap.two_dials
Window.FactorGap.passes_both
Window.FactorGap.agreement_is_not_a_hit
Window.FactorGap.repeats323
Window.FactorGap.batch_eq
Window.FactorGap.direct_160
Window.FactorGap.permutes
Window.FactorGap.every_ending
Window.FactorGap.low_bits
Window.FactorGap.compatible_count
Window.FactorGap.frequency
Window.FactorGap.stride_period
Window.FactorGap.marks_iff
Window.FactorGap.all_one_view
Window.FactorGap.need_323
Window.FactorGap.nine_private
Window.FactorGap.corner
Window.FactorGap.no_binary_decoder
Window.FactorGap.at_seventeen
Window.FactorGap.at_forty_two
Window.FactorGap.power_card
Window.FactorGap.forty_thousand
Window.FactorGap.best_integer
Window.FactorGap.twenty_nine
Window.FactorGap.best_log_integer""".split()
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
 "AfterHalfway": "claim-window-center/AfterHalfway.lean"
}
MODULES=list(PRIOR)+"LargeFactor DivisorCount DepthScale ForcedCycle Spacing IntervalPairs Lanes Counts PrimeCost Needed GapMeter QuarterCut LongRows StretchBinom ShortBudget QuadraticGap OneDissent GapAudit TwinDials WithinEnding DistantView ExtraMemory DialsAudit TwoTwentyNines PeakAudit".split()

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
    with tempfile.TemporaryDirectory(prefix="factor-gap-") as tmp:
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
            if m in ("GapAudit","DialsAudit","PeakAudit"):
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
        proof=d/"factor-gap.ndjson"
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
