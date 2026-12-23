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
NAMES="""Window.Warning.Lift.firstIn_spec
Window.Warning.Lift.firstIn_min
Window.Warning.Lift.least_spec
Window.Warning.Lift.firstMultiple_spec
Window.Warning.Lift.need_eq
Window.Warning.Lift.no_skip
Window.Warning.Lift.jump_iff
Window.Warning.Lift.progress
Window.Warning.Lift.search_iff
Window.Warning.Lift.response_fixed
Window.Warning.Lift.step
Window.Warning.Lift.steps
Window.Warning.Lift.preserves
Window.Warning.Lift.reflects
Window.Warning.Lift.faithful_iff
Window.Warning.Lift.dyadic
Window.Warning.Lift.catch_ninety
Window.Warning.Lift.catches_second
Window.Warning.Lift.after_thirty_three
Window.Warning.Lift.one_more_sample
Window.Warning.Lift.compare
Window.Warning.Lift.strict_runs
Window.Warning.Lift.later_power
Window.Warning.Lift.separation
Window.Warning.Lift.same_halfway_branch
Window.Warning.Lift.branch_start
Window.Warning.Lift.gap
Window.Warning.Lift.empty_view
Window.Warning.Lift.private_sharp_iff
Window.Warning.Lift.one_bit_iff
Window.Warning.Lift.window_iff
Window.Warning.Lift.last_needed
Window.Warning.Lift.sixteen_costs
Window.Warning.Lift.inverse_range
Window.Warning.Lift.reaches
Window.Warning.Lift.inverse_iff
Window.Warning.Lift.dyadic_inverse
Window.Warning.Lift.rebuild_spec
Window.Warning.Lift.certificate_iff
Window.Warning.Lift.advance
Window.Warning.Lift.grow
Window.Warning.Lift.later_hit
Window.Warning.Lift.fixed_iff
Window.Warning.Lift.period_upper
Window.Warning.Lift.period_iff
Window.Warning.Lift.trace_iff
Window.Warning.Lift.pulse
Window.Warning.sixteen_next
Window.Warning.sixteen_below
Window.Warning.sixteen_powers_below
Window.Warning.first_33_zeroes
Window.Warning.thirty_three_prices
Window.Warning.seventeenth_swap
Window.Warning.at_thirty_three
Window.Warning.Lift.alone_iff
Window.Warning.Lift.unpack
Window.Warning.Lift.private_floor
Window.Warning.Lift.dyadic_cost
Window.Warning.Lift.valid33
Window.Warning.Lift.valid440
Window.Warning.Lift.valid6800
Window.Warning.Lift.valid8205""".split()
ALLOWED={"propext","Classical.choice","Quot.sound"}
PRIOR={"Capacity":"claim-window-wisp/model/Capacity.lean","KSwaps":"claim-window-k-swaps/KSwaps.lean",
       "Seven":"claim-window-warning/Seven.lean","Warnings":"claim-window-warning/Warnings.lean",
       "FiveSwaps":"claim-window-five/FiveSwaps.lean",
       "SevenSwaps":"claim-window-seven/SevenSwaps.lean","OddLimit":"claim-window-seven/OddLimit.lean",
       "NineSwaps":"claim-window-nine/NineSwaps.lean","OddMultiple":"claim-window-thirteen/OddMultiple.lean",
       "OddRows":"claim-window-thirteen/OddRows.lean"}
NEW="Pulse Column Period Inverse Resume Handoff Gap LiftBound Table16 Reach16 Advance Controls16 Audit16".split()
MODULES=list(PRIOR)+NEW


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
    with tempfile.TemporaryDirectory(prefix="sixteen-proof-") as tmp:
        d=Path(tmp)
        shutil.copyfile(ROOT/"lean-toolchain",d/"lean-toolchain")
        env=dict(os.environ)
        env["LEAN_PATH"]=tmp
        def run(*cmd, cap=1200):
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
            if m=="Audit16":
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
        proof=d/"sixteen.ndjson"
        with proof.open("xb") as out:
            subprocess.run(["leanexport","Audit16","--",*NAMES],env=env,cwd=d,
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
    previous=ROOT/"checked.json"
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
