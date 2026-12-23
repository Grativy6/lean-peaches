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
NAMES="""Window.Block.two_ne
Window.Block.cast_dvd
Window.Block.unit_cast
Window.Block.One.nodiv
Window.Block.One.ofOdd
Window.Block.One.mul
Window.Block.One.add
Window.Block.One.inverse
Window.Block.Smooth.constant
Window.Block.Smooth.add
Window.Block.Smooth.sub
Window.Block.Smooth.mul
Window.Block.Smooth.double
Window.Block.Smooth.down
Window.Block.Smooth.average
Window.Block.part_mul
Window.Block.odd_inv
Window.Block.O_one
Window.Block.reciprocal_one
Window.Block.inverse_sub
Window.Block.reciprocal_diff
Window.Block.pair_one
Window.Block.across
Window.Block.pair_sum
Window.Block.within
Window.Block.block_sum
Window.Block.harmonic_pairs
Window.Block.paired_normal
Window.Block.harmonic_normal
Window.Block.run_split
Window.Block.small_dvd
Window.Block.small_mul
Window.Block.slope_part
Window.Block.product_step
Window.Block.wave_double
Window.Block.harmonic_double
Window.Block.perturbation
Window.Block.normal_wave
Window.Block.run_one
Window.Block.run_choose
Window.Block.even_run
Window.Block.meter_count
Window.Block.meter_step
Window.Block.meter_full
Window.Block.odd_terms
Window.Block.meter_normal
Window.Block.depth_of_form
Window.Block.depth_form
Window.Block.depth_exists
Window.Block.count_depth
Window.Block.trailing_of_depth
Window.Block.true_depth
Window.Block.reading_depth
Window.Block.run_nil
Window.Block.harmonic_meter
Window.Block.odd_denom
Window.Block.numerator_depth
Window.Block.old_price
Window.Block.high_count
Window.Block.high_exclusion
Window.Block.depth_cap
Window.Block.tighter_divisor
Window.Block.tighter_test
Window.Block.stop_pos
Window.Block.stop_at
Window.Block.log_odd
Window.Block.cap_cases
Window.Block.extra_places
Window.Block.exact_saving
Window.Block.improvement
Window.Block.trailing_power
Window.Block.all_ones
Window.Block.sharp_off_powers
Window.Block.common_split
Window.Block.coprime_common
Window.Block.lcm_split
Window.Block.all_ones_iff
Window.Block.stop_eq
Window.Block.four_lcm
Window.Block.optimal_at
Window.Block.optimal_uniform
Window.Block.across_split
Window.Block.lcm_bridge
Window.Block.half_choose
Window.Block.half_price
Window.Block.lcm_band
Window.Block.sharp_band
Window.Block.best_numerator
Window.Block.band_bits
Window.Block.no_fewer
Window.Block.unique_ending
Window.Block.optimal_odd
Window.Block.ordinary
Window.Block.meters
Window.Block.old_new
Window.Block.above_all_ones""".split()
ALLOWED={"propext","Classical.choice","Quot.sound"}
PRIOR={"Capacity":"claim-window-wisp/model/Capacity.lean","KSwaps":"claim-window-k-swaps/KSwaps.lean",
       "Seven":"claim-window-warning/Seven.lean","Warnings":"claim-window-warning/Warnings.lean",
       "FiveSwaps":"claim-window-five/FiveSwaps.lean",
       "SevenSwaps":"claim-window-seven/SevenSwaps.lean","OddLimit":"claim-window-seven/OddLimit.lean",
       "NineSwaps":"claim-window-nine/NineSwaps.lean","OddMultiple":"claim-window-thirteen/OddMultiple.lean",
       "OddRows":"claim-window-thirteen/OddRows.lean"}
MODULES=list(PRIOR)+"BlockRing HarmonicPair Harmonic BlockProduct Perturb Meter Depth OldNumerator Tighter Savings FourTimes LcmBand OddFrontier BlockAudit".split()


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
    with tempfile.TemporaryDirectory(prefix="oddblocks-") as tmp:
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
            if m=="BlockAudit":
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
        proof=d/"oddblocks.ndjson"
        with proof.open("xb") as out:
            subprocess.run(["leanexport","BlockAudit","--",*NAMES],env=env,cwd=d,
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
