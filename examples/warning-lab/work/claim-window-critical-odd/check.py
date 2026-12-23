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
BASE_NAMES="""Window.Block.factor_read
Window.Block.row_extend
Window.Block.product_response
Window.Block.start_wave
Window.Block.start_product
Window.Block.more_wave
Window.Block.Smooth.cross
Window.Block.cross_eq
Window.Block.smooth_correction
Window.Block.correction_rule
Window.Block.can_pair
Window.Block.stitch
Window.Block.wave_response
Window.Block.width_pos
Window.Block.limit_succ
Window.Block.limit_next
Window.Block.limit_large
Window.Block.position_eq
Window.Block.positive_position
Window.Block.record
Window.Block.two_control
Window.Block.calibrated
Window.Block.save_four
Window.Block.doubled_price
Window.Block.special_band
Window.Block.total_bits
Window.Block.Candidate.size
Window.Block.Candidate.not_four
Window.Block.One.strip
Window.Block.One.cancel
Window.Block.Candidate.full
Window.Block.rate
Window.Block.Candidate.same_bits
Window.Block.unique_parity
Window.Block.limit_odd
Window.Block.big_limit
Window.Block.four_available
Window.Block.enough_zeros
Window.Block.eligible
Window.Block.two_eligible
Window.Block.even_unique
Window.Block.aligned
Window.Block.odd_unique
Window.Block.twice_needed
Window.Block.room_first
Window.Block.step_factor
Window.Block.first_value
Window.Block.first_compare
Window.Block.exact_cancel
Window.Block.Candidate.odd_price
Window.Block.Candidate.odd_large
Window.Block.central_square_bound
Window.Block.save_32
Window.Block.large_doubling
Window.Block.advance
Window.Block.stronger
Window.Block.long_band
Window.Block.scale_pool
Window.Block.pool_pos
Window.Block.pool_lt
Window.Block.upper_lt
Window.Block.Candidate.divides
Window.Block.Candidate.tail
Window.Block.Candidate.follows
Window.Block.lower_bound
Window.Block.recover
Window.Block.single_test
Window.Block.live_small
Window.Block.remove_factor
Window.Block.outside
Window.Block.ordinary_or_one
Window.Block.ordinary_if
Window.Block.even_divisor
Window.Block.unique_outside
Window.Block.complementary
Window.Block.gap15
Window.Block.gap31
Window.Block.only65
Window.Block.real65
Window.Block.short_17
Window.Block.gone15
Window.Block.gone31
Window.Block.segment_test
Window.Block.log_limit
Window.Block.balanced
Window.Block.as_limit
Window.Block.bigger_limit
Window.Block.not_ordinary
Window.Block.outside_iff
Window.Block.exception_is_real
Window.Block.split63
Window.Block.check_sums
Window.Block.table16
Window.Block.under18
Window.Block.check17
Window.Block.high_check
Window.Block.upper17
Window.Block.first_open
Window.Block.no_exception_below
Window.Block.later_iff""".split()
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
 "BlockRing": "claim-window-odd-blocks/BlockRing.lean",
 "HarmonicPair": "claim-window-odd-blocks/HarmonicPair.lean",
 "Harmonic": "claim-window-odd-blocks/Harmonic.lean",
 "BlockProduct": "claim-window-odd-blocks/BlockProduct.lean",
 "Perturb": "claim-window-odd-blocks/Perturb.lean",
 "Meter": "claim-window-odd-blocks/Meter.lean",
 "Depth": "claim-window-odd-blocks/Depth.lean",
 "OldNumerator": "claim-window-odd-blocks/OldNumerator.lean",
 "Tighter": "claim-window-odd-blocks/Tighter.lean",
 "Savings": "claim-window-odd-blocks/Savings.lean",
 "FourTimes": "claim-window-odd-blocks/FourTimes.lean",
 "LcmBand": "claim-window-odd-blocks/LcmBand.lean",
 "OddFrontier": "claim-window-odd-blocks/OddFrontier.lean"
}
BASE_MODULES=list(PRIOR)+"ProductResponse ResponseTools BlockResponse Calibrate ShortLCM SeparationOdd HalfSector OddDistance LongLCM Complement OutsideLCM SmallMultipliers BalancedOdd OneRival OutsideTable Block17 LaterOdd OddRivalAudit".split()

EXTRA_NAMES="""Window.Block.square_gain
Window.Block.central_pay
Window.Block.middle_price
Window.Block.scale_price
Window.Block.from_twelve
Window.Block.scale_lcm
Window.Block.above_k
Window.Block.uniform_bound
Window.Block.initial_band
Window.Block.paid_band
Window.Block.paid_bits
Window.Block.five_saved
Window.Block.square_saved
Window.Block.first_sharp""".split()
BAND_NAMES=BASE_NAMES+EXTRA_NAMES
BAND_MODULES=BASE_MODULES+["ScalePay","FiveSaved","BandEdgeAudit"]

NAMES=BAND_NAMES+"""Window.Block.both_sides
Window.Block.equal_parity
Window.Block.three_formula
Window.Block.three_slope
Window.Block.exact_scope""".split()
MODULES=BAND_MODULES+["ParityLaw","ScopeAudit"]
BATCHES={
    "initial": (BASE_MODULES,BASE_NAMES,"pins.json","replayed.json"),
    "address": (BAND_MODULES,BAND_NAMES,"full-pins.json","full-replay.json"),
    "all": (MODULES,NAMES,"scope-pins.json","scope-replay.json"),
}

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


def verify(skip_export=False,controls=False,batch="all"):
    modules,names,pinfile,_=BATCHES[batch]
    files=json.loads((ROOT/pinfile).read_bytes())
    need(files==pins(modules),"Changed source bytes")
    print("Matched",len(files),"source files",flush=True)
    with tempfile.TemporaryDirectory(prefix="odd-limit-") as tmp:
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
            if m in ("OddRivalAudit","BandEdgeAudit","ScopeAudit"):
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
        if controls and batch!="all":raise ValueError("Controls require the full set")
        if controls:
            local=d/"tests"
            local.mkdir()
            subprocess.run(["bash",str(ROOT/"controls.sh")],env=dict(env,TESTDIR=str(local)),
                           cwd=local,timeout=300,check=True,stdin=subprocess.DEVNULL)
        if skip_export:return result
        proof=d/"odd-limit.ndjson"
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
    cli.add_argument("--batch",choices=list(BATCHES),default="all",help="Select a recorded stage")
    args=cli.parse_args()
    previous=ROOT/BATCHES[args.batch][3]
    old=json.loads(previous.read_bytes()) if previous.is_file() else None
    record=verify(args.compile_only,args.controls,args.batch)
    if args.save:
        with args.save.open("x",encoding="utf-8") as out:
            json.dump(record,out,indent=2)
            out.write("\n")
    if old:
        need(all(old[k]==record[k] for k in ("sources","targets","axioms")),"Bundled record differs")
    if old and not args.compile_only:
        print("Same exported bytes as the bundled check:",old["export"]==record["export"])
    print("PASS",len(record["targets"]),"targets with",len(record.get("readers",[])),"export readers")
