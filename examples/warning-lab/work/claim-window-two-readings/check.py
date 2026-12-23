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
NAMES="""Window.Samples.total_pascal
Window.Samples.Pascal.lagged
Window.Samples.Pascal.differenced
Window.Samples.Pascal.subSMul
Window.Samples.Pascal.error
Window.Samples.err_total
Window.Samples.scaled
Window.Samples.curve_pascal
Window.Samples.curve_eq
Window.Samples.two_extra
Window.Samples.sharp_corner
Window.Samples.corner_fails
Window.Samples.one_witness
Window.Samples.cast_slope
Window.Samples.same_slope
Window.Samples.two_readings
Window.Samples.one_too_many
Window.Samples.opposite
Window.Samples.exact_precision
Window.Samples.straight
Window.Samples.spacing_mul
Window.Samples.spacing_pos
Window.Samples.phase_small
Window.Samples.phase_eq
Window.Samples.phase_valid
Window.Samples.linear_iff
Window.Samples.spacing_pow
Window.Samples.route_spec
Window.Samples.route_unique
Window.Samples.route_bound
Window.Samples.route_empty
Window.Samples.necessary
Window.Samples.retain
Window.Samples.first_free
Window.Samples.finish_iff
Window.Samples.one_left
Window.Samples.past
Window.Samples.cut_none
Window.Samples.pair_branches
Window.Samples.jump_branch
Window.Samples.scan_iff
Window.Samples.between_iff
Window.Samples.above_iff
Window.Samples.from_half
Window.Samples.later_iff
Window.Samples.odd_iff
Window.Samples.all_odd_iff
Window.Samples.gather
Window.Samples.empty43
Window.Samples.empty45
Window.Samples.empty47
Window.Samples.empty49
Window.Samples.empty51
Window.Samples.empty53
Window.Samples.empty55
Window.Samples.empty57
Window.Samples.empty59
Window.Samples.empty61
Window.Samples.empty63
Window.Samples.exception
Window.Samples.through_sixty_three
Window.Samples.odd_sixty_three
Window.Samples.blind_zero
Window.Samples.slope_at
Window.Samples.twice
Window.Samples.Stable.move
Window.Samples.Stable.up
Window.Samples.Stable.lift
Window.Samples.Stable.tick
Window.Samples.Stable.rise
Window.Samples.depth_mul_odd
Window.Samples.Stable.odd_jump
Window.Samples.depth_at
Window.Samples.Stable.precision
Window.Samples.Stable.public
Window.Samples.reverse_lt
Window.Samples.Stable.reach
Window.Samples.Stable.read_iff
Window.Samples.Stable.unique
Window.Samples.responsive
Window.Samples.dyadic_stable
Window.Samples.Stable.route_iff
Window.Samples.Stable.dies_iff
Window.Samples.dyadic_jump
Window.Samples.precision_next
Window.Samples.improve
Window.Samples.inv_correct
Window.Samples.zeroDigit_lt
Window.Samples.zeroDigit_ok
Window.Samples.odd_after
Window.Samples.chooseHigh_lt
Window.Samples.Stable.chooseHigh_ok
Window.Samples.Stable.chooseHigh_eq
Window.Samples.climb_ok
Window.Samples.climb_valid
Window.Samples.climb_iff
Window.Samples.edge_step
Window.Samples.edge_large
Window.Samples.band_hit
Window.Samples.forced_row
Window.Samples.band_injective
Window.Samples.band_card
Window.Samples.has_band
Window.Samples.every_dyadic_hit
Window.Samples.final0
Window.Samples.final1
Window.Samples.final2
Window.Samples.final3
Window.Samples.final4
Window.Samples.final5
Window.Samples.final6
Window.Samples.final7
Window.Samples.final8
Window.Samples.final9
Window.Samples.final10
Window.Samples.final11
Window.Samples.final12
Window.Samples.final13
Window.Samples.final14
Window.Samples.final15
Window.Samples.lift_floor
Window.Samples.initial
Window.Samples.stage19
Window.Samples.best_stage19
Window.Samples.next16
Window.Samples.million_bits
Window.Samples.example17
Window.Samples.example42
Window.Samples.stable_seven
Window.Samples.seventh_at_every_depth
Window.Samples.seven_first_two
Window.Samples.borderline
Window.Samples.first_rejection""".split()
NAMES+="""Window.Samples.wrap
Window.Samples.exponent_mod
Window.Samples.count_mod
Window.Samples.smallReading_eq
Window.Samples.gate_exact
Window.Samples.passage
Window.Samples.pc0
Window.Samples.pc1
Window.Samples.pc2
Window.Samples.pc3
Window.Samples.pc4
Window.Samples.pc5
Window.Samples.pc6
Window.Samples.pc7
Window.Samples.pc8
Window.Samples.pc9
Window.Samples.pc10
Window.Samples.pc11
Window.Samples.pc12
Window.Samples.pc13
Window.Samples.pc14
Window.Samples.pc15
Window.Samples.all_pairs
Window.Samples.short_ending
Window.Samples.belt_mod
Window.Samples.gate_to_high
Window.Samples.first_pass
Window.Samples.end_size
Window.Samples.joined_first
Window.Samples.bracket
Window.Samples.only_joint
Window.Samples.earliest
Window.Samples.second_meter
Window.Samples.third_meter
Window.Samples.counterfeit
Window.Samples.beyond585
Window.Samples.final_interval""".split()
ALLOWED={"propext","Classical.choice","Quot.sound"}
PRIOR={"Capacity":"claim-window-wisp/model/Capacity.lean","KSwaps":"claim-window-k-swaps/KSwaps.lean",
       "Seven":"claim-window-warning/Seven.lean","Warnings":"claim-window-warning/Warnings.lean",
       "FiveSwaps":"claim-window-five/FiveSwaps.lean",
       "SevenSwaps":"claim-window-seven/SevenSwaps.lean","OddLimit":"claim-window-seven/OddLimit.lean",
       "NineSwaps":"claim-window-nine/NineSwaps.lean","OddMultiple":"claim-window-thirteen/OddMultiple.lean",
       "OddRows":"claim-window-thirteen/OddRows.lean"}
for name in "Pulse Column Period Inverse Resume Handoff Gap LiftBound".split():
    PRIOR[name]="claim-window-sixteen/"+name+".lean"
for name in "BlockRing HarmonicPair Harmonic BlockProduct Perturb Meter Depth OldNumerator Tighter".split():
    PRIOR[name]="claim-window-odd-blocks/"+name+".lean"
MODULES=list(PRIOR)+"PascalError Curvature TwoReadings LinearClass Route Scan FindAll Batches Through53 Through61 Through63 Verified Stable FullBranch Continue JumpSize Double Climb Bands Last0 Last1 Last2 Last3 MillionBits Controls SampleAudit HighGate SmallGate Gate0 Gate1 Gate2 Gate3 FirstSurvivor GateAudit".split()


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
    files=json.loads((ROOT/"sources.json").read_bytes())
    need(files==pins(),"Changed source bytes")
    print("Matched",len(files),"source files",flush=True)
    with tempfile.TemporaryDirectory(prefix="two-readings-") as tmp:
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
            if m in {"SampleAudit","GateAudit"}:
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
        proof=d/"two-readings.ndjson"
        with proof.open("xb") as out:
            subprocess.run(["leanexport","GateAudit","--",*NAMES],env=env,cwd=d,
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
    previous=ROOT/"proof.json"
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
