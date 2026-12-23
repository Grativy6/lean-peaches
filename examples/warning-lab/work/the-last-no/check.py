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
NAMES="""EarnedShelf.Learning.fact_iff_no_counterexample
EarnedShelf.Learning.retains
EarnedShelf.Learning.new_fact_iff
EarnedShelf.Learning.learns_iff_excludes
EarnedShelf.Learning.learns_about_iff
EarnedShelf.Learning.one_exclusion_iff
EarnedShelf.Learning.settled_has_no_single_exclusion
EarnedShelf.Learning.settled_iff_no_pair
EarnedShelf.Learning.all_pair_tests
EarnedShelf.Placement.last_shelf
EarnedShelf.Placement.excludes_rivals
EarnedShelf.Placement.partition_iff
EarnedShelf.Placement.gap
EarnedShelf.Placement.overlap
EarnedShelf.Placement.contradiction
EarnedShelf.Reading.actual_survives
EarnedShelf.Reading.read_more
EarnedShelf.Reading.hit_every_rival
EarnedShelf.Reading.budget_iff
EarnedShelf.Reading.whole_suffices_iff
EarnedShelf.Reading.unseen_neighbour
EarnedShelf.Reading.needs_all_iff
EarnedShelf.Reading.fixed_plan_iff
EarnedShelf.Majority.scan_correct
EarnedShelf.Majority.scan_calls
EarnedShelf.Majority.force_all
EarnedShelf.Majority.worst_case
EarnedShelf.Majority.budget_iff
EarnedShelf.Majority.majority_budget
EarnedShelf.Majority.split_count
EarnedShelf.Majority.certificate_iff
EarnedShelf.Majority.majority_certificate
EarnedShelf.Majority.earns_certificate
EarnedShelf.Scores.low_allowed
EarnedShelf.Scores.high_allowed
EarnedShelf.Scores.limits
EarnedShelf.Scores.above_iff
EarnedShelf.Scores.below_iff
EarnedShelf.Scores.two_completions_iff
EarnedShelf.Scores.edge_score
EarnedShelf.Scores.wins_iff
EarnedShelf.Majority.parity_iff
EarnedShelf.Majority.path_agreement
EarnedShelf.Majority.parity_every_book
EarnedShelf.Majority.any_yes_iff
EarnedShelf.Majority.any_no_certificate
EarnedShelf.Majority.any_yes_certificate
EarnedShelf.Majority.uniform_iff
EarnedShelf.Majority.uniform_three
EarnedShelf.Reading.each_page_has_a_rival
EarnedShelf.Reading.all_policies_iff
EarnedShelf.Reading.every_policy_independent_pages
EarnedShelf.Majority.first_no
EarnedShelf.Majority.same_next_query
EarnedShelf.Majority.last_positive
EarnedShelf.Gremlin.detect_iff
EarnedShelf.Gremlin.split_hit
EarnedShelf.Gremlin.false_edge
EarnedShelf.Gremlin.one_window
EarnedShelf.Gremlin.no_iff
EarnedShelf.Gremlin.yes_iff
EarnedShelf.Gremlin.no_lower
EarnedShelf.Gremlin.stops_length
EarnedShelf.Gremlin.stops_inside
EarnedShelf.Gremlin.x_blocks
EarnedShelf.Gremlin.best_no_iff
EarnedShelf.Gremlin.middle_x
LastStep.disagree
LastStep.learn_when_settled
LastStep.Two.start
LastStep.Two.last
LastStep.first_is_last_iff
LastStep.decides_iff
LastStep.other_bit
LastStep.no_spare_bit
LastStep.one_bit_exists
LastStep.letters
LastStep.one_word
LastStep.starts_late
LastStep.short
LastStep.quiet_prefix
LastStep.alter_prefix
LastStep.quiet_no
LastStep.must_eight
LastStep.later_prefix
LastStep.later_yes
LastStep.later_no
LastStep.tail_needed
LastStep.copy_read
LastStep.exact_plan
LastStep.seven_already
LastStep.endpoints
LastStep.in_tail
LastStep.no_repeat
LastStep.unskippable
LastStep.fixed_price""".split()
ALLOWED={"propext","Classical.choice","Quot.sound"}
PRIOR={}
MODULES="EarnedShelf LastStep PageEight FullTail FixedPrice LastAudit".split()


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
    with tempfile.TemporaryDirectory(prefix="last-no-") as tmp:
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
            report=run("lean","-j1","-s65536","-DwarningAsError=true","-o",m+".olean",file)
            if m=="LastAudit":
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
        proof=d/"last-no.ndjson"
        with proof.open("xb") as out:
            subprocess.run(["leanexport","LastAudit","--",*NAMES],env=env,cwd=d,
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
