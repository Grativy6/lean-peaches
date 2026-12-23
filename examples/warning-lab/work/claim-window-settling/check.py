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
NAMES="""Window.Settling.disconnected
Window.Settling.missing
Window.Settling.follow
Window.Settling.open_at
Window.Settling.end_slope
Window.Settling.slope_bounds
Window.Settling.data_at_middle
Window.Settling.filled
Window.Settling.reserve
Window.Settling.quiet_start
Window.Settling.quiet_count
Window.Settling.many
Window.Settling.small_settles
Window.Settling.not_enough
Window.Settling.pass_fixed
Window.Settling.fixed_bounded
Window.Settling.bounded_below
Window.Settling.below_pass
Window.Settling.bounded_iff_fixed
Window.Settling.passed_iff_fixed
Window.Settling.below_iff_fixed
Window.Settling.dichotomy
Window.Settling.fixed_at
Window.Settling.settled_iff
Window.Settling.centre_odd
Window.Settling.centre_depth
Window.Settling.nested
Window.Settling.coherent
Window.Settling.cubic
Window.Settling.cast_twos
Window.Settling.odd_remove
Window.Settling.square_depth
Window.Settling.remove_six
Window.Settling.around_centre
Window.Settling.quiet_three
Window.Settling.reaches_line
Window.Settling.never
Window.Settling.always_open
Window.Settling.optimal_price
Window.Settling.falling_degree
Window.Settling.cleared_degree
Window.Settling.falling_at
Window.Settling.cleared_at
Window.Settling.remainder
Window.Settling.near_change
Window.Settling.expand
Window.Settling.critical_digit
Window.Settling.open_critical
Window.Settling.near_spread
Window.Settling.strip_factor
Window.Settling.force_cloud
Window.Settling.critical_unbounded
Window.Settling.critical_iff
Window.Settling.finite_exclusion
Window.Settling.finite_at
Window.Settling.level_degree
Window.Settling.near_divides
Window.Settling.decision
Window.Settling.by_deadline
Window.Settling.fixed_constant
Window.Settling.settled_of_test
Window.Settling.mod_falling
Window.Settling.reduce_p
Window.Settling.reduce_level
Window.Settling.distinct_product
Window.Settling.prime_test
Window.Settling.prime_constant
Window.Settling.prime_settled
Window.Settling.coarsen
Window.Settling.Reports.compatible
Window.Settling.visible
Window.Settling.realize
Window.Settling.eval_nat
Window.Settling.eval_slope
Window.Settling.near_iff
Window.Settling.near_point
Window.Settling.point_near
Window.Settling.exceptional_iff
Window.Settling.exceptional_count
Window.Settling.cancel_row
Window.Settling.cancel_value
Window.Settling.mirror_stream
Window.Settling.reflected
Window.Settling.pair_card
Window.Settling.mirror_line
Window.Settling.mirror_never
Window.Settling.separation
Window.Settling.same_iff
Window.Settling.at_most
Window.Settling.two_only
Window.Settling.three_price
Window.Settling.no_constant
Window.Settling.simple_witness
Window.Settling.common_factor
Window.Settling.repeated
Window.Settling.no_square
Window.Settling.mod_split
Window.Settling.single_factor
Window.Settling.root_free
Window.Settling.linear_coprime
Window.Settling.small_square
Window.Settling.test_of_no_square
Window.Settling.inherited
Window.Settling.near_prime
Window.Settling.after_prime
Window.Settling.even_after
Window.Settling.offset
Window.Settling.shifted_family
Window.Settling.two_primes
Window.Settling.exact_norm
Window.Settling.norm_test
Window.Settling.nat_test
Window.Settling.finite_neighbour
Window.Settling.evaluated
Window.Settling.countercheck
Window.Settling.pair_exact
Window.Settling.list_degree
Window.Settling.all_lists
Window.Settling.values_iff
Window.Settling.test_iff
Window.Settling.evidence_iff
Window.Settling.probe_sound
Window.Settling.eventually_answers
Window.Settling.next_round
Window.Settling.closer
Window.Settling.seek_sound
Window.Settling.resolution
Window.Settling.stays_iff
Window.Settling.zero_decision
Window.Settling.long_end
Window.Settling.one_per_end
Window.Settling.at_most_k
Window.Settling.band_limit
Window.Settling.permanent_band
Window.Settling.eighteen_band
Window.Settling.fixed_band
Window.Settling.eighteen_length
Window.Settling.within_all
Window.Settling.after37
Window.Settling.initial18
Window.Settling.next_width
Window.Settling.sparsity18
Window.Settling.later_bits18
Window.Settling.eighteen_shape
Window.Settling.ten_digit_split
Window.Settling.fork_at_sixteen
Window.Settling.same_until
Window.Settling.changed
Window.Settling.fixed378
Window.Settling.needle
Window.Settling.sharp_meter
Window.Settling.regular17
Window.Settling.even16
Window.Settling.even18
Window.Settling.check17""".split()
NAMES+="""Window.Settling.join_eq
Window.Settling.visit_eq
Window.Settling.inspect_eq
Window.Settling.quick_eq
Window.Settling.fast_matches
Window.Settling.rapid_eq
Window.Settling.rapid_sound
Window.Settling.constant_reports
Window.Settling.always_possible
Window.Settling.finite_yes
Window.Settling.fork_anywhere
Window.Settling.no_negative_label
Window.Settling.same_observation""".split()
ALLOWED={"propext","Classical.choice","Quot.sound"}
PRIOR={"Capacity":"claim-window-wisp/model/Capacity.lean","KSwaps":"claim-window-k-swaps/KSwaps.lean",
       "Seven":"claim-window-warning/Seven.lean","Warnings":"claim-window-warning/Warnings.lean",
       "FiveSwaps":"claim-window-five/FiveSwaps.lean",
       "SevenSwaps":"claim-window-seven/SevenSwaps.lean","OddLimit":"claim-window-seven/OddLimit.lean",
       "NineSwaps":"claim-window-nine/NineSwaps.lean","OddMultiple":"claim-window-thirteen/OddMultiple.lean",
       "OddRows":"claim-window-thirteen/OddRows.lean"}
for name in "Pulse Column Period Inverse Resume Handoff Gap LiftBound Advance".split():
    PRIOR[name]="claim-window-sixteen/"+name+".lean"
for name in "Branches Binomial AnyLimit AnyJump".split():
    PRIOR[name]="claim-window-binary/"+name+".lean"
for name in "Interpolation Endings CoverBound Slice FullDepth DeepCount ZeroPlaces Prices".split():
    PRIOR[name]="claim-window-cover/"+name+".lean"
for name in "BlockRing HarmonicPair Harmonic BlockProduct Perturb Meter Depth".split():
    PRIOR[name]="claim-window-odd-blocks/"+name+".lean"
for name in "PascalError Curvature TwoReadings LinearClass Route Stable FullBranch Continue".split():
    PRIOR[name]="claim-window-two-readings/"+name+".lean"
for name in "Census Permanent Plateau AtLength Price ExamplesStable ForkFlow Twelfth".split():
    PRIOR[name]="claim-window-stable/"+name+".lean"
for name in "OldNumerator Tighter".split():
    PRIOR[name]="claim-window-odd-blocks/"+name+".lean"
for name in "Scan FindAll".split():
    PRIOR[name]="claim-window-two-readings/"+name+".lean"
MODULES=list(PRIOR)+"Unknown Lower Dichotomy Centre SharpLine Cleared Critical Equivalence Deadline PrimeLevel Readout Exceptional Mirror TwoStreams Repeated OnePrime NearPrime Transfer Countercheck Witness Search BandsAgain Eighteen ControlsSettle SettlingAudit ShortCircuit Continuation FullAudit".split()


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
    with tempfile.TemporaryDirectory(prefix="settling-") as tmp:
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
            if m in {"SettlingAudit","FullAudit"}:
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
        shutil.copyfile(ROOT/"RunFast.lean",d/"RunFast.lean")
        output=run("lean","-j1","-DwarningAsError=true","--run","RunFast.lean")
        need(output.splitlines()==(ROOT/"fast.txt").read_text().splitlines(),"Executable observations differ")
        print("Matched",len(output.splitlines()),"executable rows",flush=True)
        proof=d/"settling.ndjson"
        with proof.open("xb") as out:
            subprocess.run(["leanexport","FullAudit","--",*NAMES],env=env,cwd=d,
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
