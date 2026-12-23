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
NAMES="""Window.Live.higher_misses
Window.Live.step_echo
Window.Live.separate
Window.Live.same_iff
Window.Live.join_iff
Window.Live.transfer
Window.Live.private_lower
Window.Live.subtract_same
Window.Live.private_upper
Window.Live.cutoff
Window.Live.through_gap
Window.Live.within_gap
Window.Live.stride_bounds
Window.Live.parity_phase
Window.Live.one_private
Window.Live.no_private
Window.Live.no_public
Window.Live.empty_space
Window.Live.empty_exact
Window.Live.rounding
Window.Live.empty_bits
Window.Live.essential
Window.Live.read_exact
Window.Live.inspect
Window.Live.fixed_iff
Window.Live.segment_enough
Window.Live.shifted
Window.Live.short_pair
Window.Live.triple
Window.Live.exact_window
Window.Live.single_row
Window.Live.incidence
Window.Live.data_exact
Window.Live.two_marks
Window.Live.marks
Window.Live.minimum14
Window.Live.tell_apart
Window.Live.ten_distinguish
Window.Live.ten_iff
Window.Live.fewer
Window.Live.record_parity
Window.Live.serial
Window.Live.yes_bound
Window.Live.tree_bound
Window.Live.eight_floor
Window.Live.early_iff
Window.Live.extra_phase
Window.Live.early_floor
Window.Live.changed
Window.Live.eight_table
Window.Live.eight_distinguish
Window.Live.eight_iff
Window.Live.five_table
Window.Live.clock_exact
Window.Live.five_unique
Window.Live.five_suffices
Window.Live.flag_lower
Window.Live.flag_upper
Window.Live.early_only
Window.Live.better_note
Window.Live.only14
Window.Live.first_fourteen
Window.Live.ten_fixed
Window.Live.eight_adaptive
Window.Live.eight_flag
Window.Live.five_adaptive
Window.Live.two_control
Window.Live.three_control
Window.Live.sixteen_frontier""".split()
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
    "AfterHalfway": "claim-window-center/AfterHalfway.lean",
    "Base14": "claim-window-fourteen/Base14.lean",
    "Branches14": "claim-window-fourteen/Branches14.lean",
    "Reach14": "claim-window-fourteen/Reach14.lean",
    "Threshold14": "claim-window-fourteen/Threshold14.lean",
    "Arch14": "claim-window-fourteen/Arch14.lean",
    "Vectors14": "claim-window-fourteen/Vectors14.lean",
    "BasisData14": "claim-window-fourteen/BasisData14.lean",
    "Order14": "claim-window-fourteen/Order14.lean",
    "Norm14": "claim-window-fourteen/Norm14.lean",
    "Roots14": "claim-window-fourteen/Roots14.lean",
    "Quadratic14": "claim-window-fourteen/Quadratic14.lean",
    "Paired14": "claim-window-fourteen/Paired14.lean",
    "PairTag14": "claim-window-fourteen/PairTag14.lean",
    "Mass14": "claim-window-fourteen/Mass14.lean",
    "Size14": "claim-window-fourteen/Size14.lean",
    "Boxes14": "claim-window-fourteen/Boxes14.lean",
    "Congruence14": "claim-window-fourteen/Congruence14.lean",
    "Force14": "claim-window-fourteen/Force14.lean",
    "Depend14": "claim-window-fourteen/Depend14.lean",
    "Patch14": "claim-window-fourteen/Patch14.lean",
    "Combine14": "claim-window-fourteen/Combine14.lean",
    "Parity14": "claim-window-fourteen/Parity14.lean",
    "Independent14": "claim-window-fourteen/Independent14.lean",
    "Read14": "claim-window-fourteen/Read14.lean",
    "Data14": "claim-window-fourteen/Data14.lean",
    "Checks14": "claim-window-fourteen/Checks14.lean",
    "Separator14": "claim-window-fourteen/Separator14.lean",
    "Pivot14": "claim-window-fourteen/Pivot14.lean",
    "Tables14": "claim-window-fourteen/Tables14.lean",
    "Adjust3For14": "claim-window-fourteen/Adjust3For14.lean",
    "Adjust5For14": "claim-window-fourteen/Adjust5For14.lean",
    "Adjust7For14": "claim-window-fourteen/Adjust7For14.lean",
    "Adjust11For14": "claim-window-fourteen/Adjust11For14.lean",
    "Adjust13For14": "claim-window-fourteen/Adjust13For14.lean",
    "Adjust14": "claim-window-fourteen/Adjust14.lean",
    "Exclusion14": "claim-window-fourteen/Exclusion14.lean",
    "FourteenSwaps": "claim-window-fourteen/FourteenSwaps.lean"
}
MODULES=list(PRIOR)+"NoEcho PublicPhase Only Inspection Consecutive Incidence TenSamples Ask Early Routes Meaning AllFour LiveAudit".split()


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
    with tempfile.TemporaryDirectory(prefix="live-") as tmp:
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
            if m=="LiveAudit":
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
        proof=d/"live.ndjson"
        with proof.open("xb") as out:
            subprocess.run(["leanexport","LiveAudit","--",*NAMES],env=env,cwd=d,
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
