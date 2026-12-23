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
NAMES="""TheSameDraw.flip_iff
TheSameDraw.same_word_different_odds
TheSameDraw.boundary_iff
TheSameDraw.universal_iff
TheSameDraw.sixty
TheSameDraw.redundant_source
DrawBatches.same_output
DrawBatches.votes_le
DrawBatches.ordered
DrawBatches.count_suffices
DrawBatches.legal_match
DrawBatches.positive
DrawBatches.between
DrawBatches.impossible
DrawBatches.necessary
DrawBatches.legal
DrawBatches.inside
DrawBatches.separated
DrawBatches.bucket
DrawBatches.works
DrawBatches.capacity_iff
DrawBatches.small_count
DrawBatches.counted
DrawBatches.play_interval
DrawBatches.recovers
DrawBatches.bits
DrawBatches.binary
DrawBatches.rounds
DrawBatches.reorder
DrawBatches.sum_bounds
DrawBatches.squeeze
DrawBatches.best
DrawBatches.distribution
DrawBatches.repeated
DrawBatches.joined
DrawBatches.spread_capacity
DrawBatches.optimal_iff
DrawBatches.more
DrawBatches.tight
DrawBatches.hundred
DrawBatches.allowance
DrawBatches.after_batch
DrawBatches.too_many
DrawBatches.allow_flexible
DrawBatches.flexible_iff
DrawBatches.no_discount
DrawBatches.even_today
DrawBatches.seventeen_choices
HonestClock.exactly
HonestClock.shrinks
HonestClock.drops
HonestClock.witness
HonestClock.longest_here
HonestClock.honest_budget
HonestClock.smaller_countdown
HonestClock.replay
HonestClock.any_length
HonestClock.no_clock
HonestClock.side_by_side
BreakIt.Rank.longest_le
BreakIt.Rank.budget_iff
BreakIt.Rank.length_le_from
BreakIt.Rank.reached_bound
BreakIt.Rank.longest_falls_from
BreakIt.Rank.longest_le_from
BreakIt.Rank.local_budget_iff
BreakIt.Rank.length_le
BreakIt.Rank.longest_spec
BreakIt.Rank.longest_falls""".split()
ALLOWED={"propext","Classical.choice","Quot.sound"}
MODULES="TheSameDraw BatchGame DrawLimit PlaceTests PlayRounds Balance EvenRounds Flexible Countdown HonestClock ClockAudit".split()


TRAIL=["MinimalTrail.replay","MinimalTrail.certificate","MinimalTrail.minimal","MinimalTrail.inevitable","MinimalTrail.in_sixty","MinimalTrail.script_replay","MinimalTrail.script_certificate","MinimalTrail.seven_at_sixty"]
def inputs(short):
    if short:return MODULES,NAMES,"clock-"
    return MODULES+["Trail","TrailAudit"],NAMES+TRAIL,"trail-"

def need(ok,msg):
    if not ok:raise RuntimeError(msg)


def digest(p):
    with p.open("rb") as f:return hashlib.file_digest(f,"sha256").hexdigest()


def source(m):
    if m=="TheSameDraw" and not (ROOT/"TheSameDraw.lean").is_file():
        return ROOT/"draw"/"TheSameDraw.lean"
    return ROOT/(m+".lean")


def pins(short=False):
    return {m+".lean":digest(source(m)) for m in inputs(short)[0]}


def verify(skip_export=False,short=False):
    modules,targets,mark=inputs(short)
    files=json.loads((ROOT/(mark+"pins.json")).read_bytes())
    need(files==pins(short),"Changed source bytes")
    print("Matched",len(files),"source files",flush=True)
    with tempfile.TemporaryDirectory(prefix="clock-") as tmp:
        d=Path(tmp)
        shutil.copyfile(ROOT/"lean-toolchain",d/"lean-toolchain")
        env=dict(os.environ)
        env["LEAN_PATH"]=tmp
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
            if m in ("ClockAudit","TrailAudit"):
                for line in report.splitlines():
                    print(line,flush=True)
                    for name in targets:
                        if line == "'"+name+"' does not depend on any axioms":
                            audit[name]=[]
                        elif line.startswith("'"+name+"' depends on axioms: ["):
                            axioms=line.split("[",1)[1].split("]",1)[0].split(", ")
                            need(set(axioms)<=ALLOWED,name)
                            audit[name]=axioms
            else:
                print("Compiled",m,flush=True)
        need(set(audit)==set(targets),"Missing axiom report")
        result={"sources":files,"lean":version,"axioms":audit,"targets":targets}
        if skip_export:return result
        proof=d/"clock.ndjson"
        with proof.open("xb") as out:
            subprocess.run(["leanexport",modules[-1],"--",*targets],env=env,cwd=d,
                           stdout=out,check=True,timeout=900,stdin=subprocess.DEVNULL)
        before=digest(proof)
        print("Export",proof.stat().st_size,before,flush=True)
        first=run("leanchecker","--from-export",proof.name).strip()
        need("Lean default kernel accepts" in first,first)
        print(first,flush=True)
        second=run("lean4lean","-v","--import",proof.name).splitlines()
        loaded={s.split("adding thmDecl ",1)[1].split()[0] for s in second if "adding thmDecl " in s}
        need(set(targets)<=loaded and second[-1].startswith("checked "),"Second reader")
        need(before==digest(proof),"Export changed between replays")
        print(second[-1],flush=True)
        result.update(export=before,export_bytes=proof.stat().st_size,readers=[first,second[-1]])
        return result


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--compile-only",action="store_true",help="Skip both export checks")
    cli.add_argument("--save",type=Path,help="Write a new local replay record")
    cli.add_argument("--before-trail",action="store_true",help="Replay the earlier 69 targets only")
    args=cli.parse_args()
    modules,targets,mark=inputs(args.before_trail)
    previous=ROOT/(mark+"replayed.json")
    old=json.loads(previous.read_bytes()) if previous.is_file() else None
    record=verify(args.compile_only,args.before_trail)
    if args.save:
        with args.save.open("x",encoding="utf-8") as out:
            json.dump(record,out,indent=2)
            out.write("\n")
    need(len(record["targets"])==len(set(record["targets"])) and set(record["targets"])==set(record["axioms"]), "Target inventory differs")
    if old:
        need(all(old[k]==record[k] for k in ("sources","targets","axioms")),"Bundled record differs")
    if old and not args.compile_only:
        print("Same exported bytes as the bundled check:",old["export"]==record["export"])
    print("PASS",len(targets),"targets with",len(record.get("readers",[])),"export readers")
