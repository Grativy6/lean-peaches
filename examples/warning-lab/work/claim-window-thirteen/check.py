"""Replay from pinned sources in a fresh directory. No tool downloads."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import sys

ROOT=Path(__file__).resolve().parent
NAMES=["Window.Warning."+s for s in """
Odd.common_pos Odd.common_dvd_product Odd.clear_odd Odd.choose_shift Odd.ways_shift Odd.all_from_tail Odd.odd_clears_iff Odd.before_return Odd.even_clears_iff
ways_mono_runs halfway_divides first_hit Odd.bound_divides_limit Odd.compact_divisor Odd.compact_test Odd.factors_iff Odd.products_iff Odd.rows_iff Odd.hits_iff Odd.combine_prod Odd.oddParts_prod Odd.parts_prod Odd.winners_iff Odd.one_unbounded Odd.range_controls
thirteen_limit thirteen_rows thirteen_inventory thirteen_count thirteen_iff thirteen_power_cases twenty_seven_prices fourteenth_swap at_twenty_seven last_two last_split thirteen_from_twelve twelve_bits_iff
""".split()]
ALLOWED={"propext","Classical.choice","Quot.sound"}
PRIOR={"Capacity":"claim-window-wisp/model/Capacity.lean","KSwaps":"claim-window-k-swaps/KSwaps.lean",
       "Seven":"claim-window-warning/Seven.lean","Warnings":"claim-window-warning/Warnings.lean",
       "FiveSwaps":"claim-window-five/FiveSwaps.lean",
       "SevenSwaps":"claim-window-seven/SevenSwaps.lean","OddLimit":"claim-window-seven/OddLimit.lean",
       "NineSwaps":"claim-window-nine/NineSwaps.lean"}
NEW=["OddMultiple","OddRows","ThirteenSwaps"]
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


def verify(skip_export=False,through27=False,explore=False):
    files=json.loads((ROOT/"sources.json").read_bytes())
    need(files==pins(),"Changed source bytes")
    targets=NAMES.copy()
    modules=MODULES.copy()
    if through27:
        extended="ExtendedOdd"
        extra=json.loads((ROOT/"extended-source.json").read_bytes())
        need(extra=={"ExtendedOdd.lean":digest(source(extended))},"Changed extended proof")
        files.update(extra)
        modules.append(extended)
        targets.append("Window.Warning.odd_to_twenty_seven")
    print("Matched",len(files),"source files",flush=True)
    with tempfile.TemporaryDirectory(prefix="thirteen-proof-") as tmp:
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
        for m in modules:
            file=m+".lean"
            shutil.copyfile(source(m),d/file)
            need(digest(d/file)==files[file],file)
            report=run("lean","-j1","-DwarningAsError=true","-o",m+".olean",file)
            if m not in PRIOR:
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
        if explore:
            shutil.copyfile(ROOT/"Explore.lean",d/"Explore.lean")
            table=run("lean","-j1","-DwarningAsError=true","Explore.lean")
            print(table,flush=True)
            report=d/"examples.log"
            report.write_text(table,encoding="utf8")
            subprocess.run([sys.executable,"-B",str(ROOT/"crosscheck.py"),"--lean",str(report)],
                           cwd=d,check=True,timeout=300)
        if skip_export:return result
        proof=d/"thirteen.ndjson"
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
    cli.add_argument("--explore",action="store_true",help="Compile and compare twenty executable rows with Python, without exporting")
    cli.add_argument("--through-27",action="store_true",help="Include the optional proof through 27 swaps")
    cli.add_argument("--save",type=Path,help="Write a new local replay record")
    args=cli.parse_args()
    if args.explore:args.compile_only=True
    previous=ROOT/("extended.json" if args.through_27 else "checked.json")
    old=json.loads(previous.read_bytes()) if previous.is_file() else None
    record=verify(args.compile_only,args.through_27,args.explore)
    if args.save:
        with args.save.open("x",encoding="utf-8") as out:
            json.dump(record,out,indent=2)
            out.write("\n")
    if old:
        need(all(old[k]==record[k] for k in ("sources","targets","axioms")),"Bundled record differs")
    if old and not args.compile_only:
        print("Same exported bytes as the bundled check:",old["export"]==record["export"])
    print("PASS",len(record["targets"]),"targets with",len(record.get("readers",[])),"export readers")
