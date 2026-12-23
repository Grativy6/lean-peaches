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
NAMES="""Window.Rung.advance
Window.Rung.step_eq
Window.Rung.higher
Window.Rung.Live.upward
Window.Rung.Live.all
Window.Rung.nested
Window.Rung.index_of
Window.Rung.reconstruct
Window.Rung.base_zero
Window.Rung.singleton_chart
Window.Rung.ready_append
Window.Rung.fork
Window.Rung.tree_chart
Window.Rung.initial
Window.Rung.complete
Window.Rung.modulus
Window.Rung.short
Window.Rung.main_label
Window.Rung.label_iff
Window.Rung.indispensable
Window.Rung.all_endings
Window.Rung.agrees
Window.Rung.weights
Window.Rung.sum_positive
Window.Rung.distinct
Window.Rung.number
Window.Rung.at_most_k
Window.Rung.edge_eq
Window.Rung.edge_step
Window.Rung.large
Window.Rung.next_bits
Window.Rung.row_forced
Window.Rung.enters
Window.Rung.occurs_before
Window.Rung.occurs
Window.Rung.all_hits
Window.Rung.later_or_small
Window.Rung.slots
Window.Rung.any_stage
Window.Rung.recorded
Window.Rung.covers
Window.Rung.sparse
Window.Rung.actual
Window.Rung.finite_equivalence
Window.Rung.beyond_every_stage
Window.Rung.sparse_all
Window.Rung.bound_all
Window.Rung.all_prices
Window.Rung.tiny_if_fixed
Window.Rung.tiny_if_stays
Window.Rung.tiny_if_resultant
Window.Rung.tiny_prime
Window.Rung.tiny_neighbours
Window.Rung.tiny_offset
Window.Rung.big_window
Window.Rung.count_to
Window.Rung.census18
Window.Rung.points
Window.Rung.price18
Window.Rung.size18
Window.Rung.active18
Window.Rung.corridor
Window.Rung.eighteen_slots
Window.Rung.exposed
Window.Rung.only_if_needed
Window.Rung.request
Window.Rung.branch0
Window.Rung.branch1
Window.Rung.branch2
Window.Rung.branch3
Window.Rung.branch4
Window.Rung.branch5
Window.Rung.branch6
Window.Rung.branch7
Window.Rung.branch8
Window.Rung.branch9
Window.Rung.branch10
Window.Rung.branch11
Window.Rung.branch12
Window.Rung.branch13
Window.Rung.branch14
Window.Rung.branch15
Window.Rung.branch16
Window.Rung.branch17
Window.Rung.reviewed
Window.Rung.named14
Window.Rung.count_slots
Window.Rung.lone
Window.Rung.real_slot
Window.Rung.rows_again
Window.Rung.false_friend
Window.Rung.fails_seven
Window.Rung.fails_early
Window.Rung.eighteen_million
Window.Difference.shift
Window.Difference.sum_shift
Window.Difference.sum_indices
Window.Difference.penultimate
Window.Difference.last
Window.Difference.all_differences
Window.Difference.two_constraints
Window.Difference.forced
Window.Difference.even_depth
Window.Difference.odd_depth
Window.Difference.ending_bound
Window.Difference.to_choose
Window.Difference.last_column
Window.Difference.growth
Window.Difference.forced_count
Window.Difference.ending_length
Window.Difference.band
Window.Difference.cost_upper
Window.Difference.first_band
Window.Difference.extend
Window.Difference.envelope
Window.Difference.universal
Window.Difference.eventually_large
Window.Difference.old_family
Window.Difference.sparse_iff""".split()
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
for name in "Census Permanent Plateau AtLength Price ForkFlow".split():
    PRIOR[name]="claim-window-stable/"+name+".lean"
PRIOR["OldNumerator"]="claim-window-odd-blocks/OldNumerator.lean"
for name in "JumpSize Double Climb HighGate".split():
    PRIOR[name]="claim-window-two-readings/"+name+".lean"
for name in "Unknown Lower Dichotomy Centre SharpLine Cleared Critical Equivalence Deadline PrimeLevel Readout Exceptional Mirror TwoStreams Repeated OnePrime NearPrime Transfer Countercheck Witness Search".split():
    PRIOR[name]="claim-window-settling/"+name+".lean"
MODULES=list(PRIOR)+"Seed Extract Collection Ending Atlas BandsLive ShortList Counting Families Orchard18 CheckGroup0 CheckGroup1 CheckGroup2 Sieve18 Differences LastDigits ShortBands DoubleLog Threshold RungAudit".split()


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
    with tempfile.TemporaryDirectory(prefix="ladders-") as tmp:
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
            if m=="RungAudit":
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
        proof=d/"ladders.ndjson"
        with proof.open("xb") as out:
            subprocess.run(["leanexport","RungAudit","--",*NAMES],env=env,cwd=d,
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
