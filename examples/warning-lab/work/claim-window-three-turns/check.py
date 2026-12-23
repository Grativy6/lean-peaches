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
NAMES="""Window.Three.positive
Window.Three.turns_iff
Window.Three.least_turns
Window.Three.compress
Window.Three.all_readings
Window.Three.exact_readings
Window.Three.shared_iff_dvd
Window.Three.shared_least
Window.Three.one_index
Window.Three.finite_test
Window.Three.slab569_0
Window.Three.safe569
Window.Three.slab2131_0
Window.Three.safe2131
Window.Three.slab5113_0
Window.Three.slab5113_4096
Window.Three.safe5113
Window.Three.slab7243_0
Window.Three.slab7243_4096
Window.Three.safe7243
Window.Three.slab8237_0
Window.Three.slab8237_4096
Window.Three.slab8237_8192
Window.Three.safe8237
Window.Three.slab8521_0
Window.Three.slab8521_4096
Window.Three.slab8521_8192
Window.Three.safe8521
Window.Three.slab9941_0
Window.Three.slab9941_4096
Window.Three.slab9941_8192
Window.Three.safe9941
Window.Three.slab10651_0
Window.Three.slab10651_4096
Window.Three.slab10651_8192
Window.Three.safe10651
Window.Three.slab11503_0
Window.Three.slab11503_4096
Window.Three.slab11503_8192
Window.Three.safe11503
Window.Three.slab1621_0
Window.Three.safe1621
Window.Three.verified
Window.Three.relevant
Window.Three.cycles
Window.Three.first_filter
Window.Three.constants
Window.Three.old_free
Window.Three.twin_free
Window.Three.lift_phase
Window.Three.raw_iff
Window.Three.phase_bound
Window.Three.table_value
Window.Three.must_appear
Window.Three.split_period
Window.Three.three_values
Window.Three.precisely_three
Window.Three.no_continuation
Window.Three.start
Window.Three.lower1
Window.Three.lower2
Window.Three.lower3
Window.Three.lower4
Window.Three.lower5
Window.Three.lower6
Window.Three.lower7
Window.Three.lower8
Window.Three.up1
Window.Three.up2
Window.Three.up3
Window.Three.up4
Window.Three.up5
Window.Three.up6
Window.Three.up7
Window.Three.up8
Window.Three.up9
Window.Three.up10
Window.Three.earlier
Window.Three.one_left
Window.Three.unlimited
Window.Three.exactly_nineteen
Window.Three.before_cut
Window.Three.after_cut
Window.Three.exactly_eighteen
Window.Three.price71
Window.Three.least_prime_limit
Window.Three.explicit_cutoff
Window.Three.width_label
Window.Three.through73
Window.Three.through79
Window.Three.through81
Window.Three.all_twelve
Window.Three.monotone_cut
Window.Three.same_branch
Window.Three.path_zero
Window.Three.trial_ok
Window.Three.one_table
Window.Three.two_table
Window.Three.path_one
Window.Three.path_two
Window.Three.first_loss
Window.Three.second_loss
Window.Three.final_loss
Window.Three.timeline
Window.Three.history_price
Window.Three.only_one_before
Window.Three.pairs
Window.Three.each_works
Window.Three.one_row
Window.Three.no_shared_exponent
Window.Three.switch_exposed
Window.Three.reading_set
Window.Three.message_size
Window.Three.exact_bits
Window.Three.no_record
Window.Three.no_message_needed
Window.Three.minimal_cycle""".split()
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
 "BothParities": "claim-window-inside/BothParities.lean",
 "InsidePrime": "claim-window-inside/InsidePrime.lean",
 "PrimeSeat": "claim-window-inside/PrimeSeat.lean",
 "ChosenDigits": "claim-window-inside/ChosenDigits.lean",
 "EveryPrice": "claim-window-inside/EveryPrice.lean",
 "TwoAnchors": "claim-window-inside/TwoAnchors.lean",
 "OneResidue": "claim-window-inside/OneResidue.lean",
 "RowMask": "claim-window-exponents/RowMask.lean",
 "Repeats": "claim-window-exponents/Repeats.lean",
 "Lifting": "claim-window-exponents/Lifting.lean",
 "RowAssembly": "claim-window-prefix/RowAssembly.lean",
 "PrimeStep": "claim-window-prefix/PrimeStep.lean",
 "Packed": "claim-window-hundred/Packed.lean",
 "ScanBlock": "claim-window-hundred/ScanBlock.lean",
 "Bridge": "claim-window-hundred/Bridge.lean",
 "Hop01": "claim-window-hundred/Hop01.lean",
 "Hop02": "claim-window-hundred/Hop02.lean",
 "Hop03": "claim-window-hundred/Hop03.lean",
 "Hop04": "claim-window-hundred/Hop04.lean",
 "Hop05": "claim-window-hundred/Hop05.lean",
 "Hop06": "claim-window-hundred/Hop06.lean",
 "Hop07": "claim-window-hundred/Hop07.lean",
 "Hop08": "claim-window-hundred/Hop08.lean",
 "Hop09": "claim-window-hundred/Hop09.lean",
 "Hop10": "claim-window-hundred/Hop10.lean",
 "Hop11": "claim-window-hundred/Hop11.lean",
 "Hop12": "claim-window-hundred/Hop12.lean",
 "Hop13": "claim-window-hundred/Hop13.lean",
 "Hop14": "claim-window-hundred/Hop14.lean",
 "Hop15": "claim-window-hundred/Hop15.lean",
 "Hop16": "claim-window-hundred/Hop16.lean",
 "Hop17": "claim-window-hundred/Hop17.lean",
 "Copies": "claim-window-exponents/Copies.lean",
 "JointReader": "claim-window-exponents/JointReader.lean",
 "Smallest": "claim-window-exponents/Smallest.lean",
 "WhatCounts": "claim-window-exponents/WhatCounts.lean",
 "Meters00": "claim-window-exponents/Meters00.lean",
 "Meters01": "claim-window-exponents/Meters01.lean",
 "Meters02": "claim-window-exponents/Meters02.lean",
 "Meters03": "claim-window-exponents/Meters03.lean",
 "Meters04": "claim-window-exponents/Meters04.lean",
 "Anchor16": "claim-window-exponents/Anchor16.lean",
 "Meters05": "claim-window-exponents/Meters05.lean",
 "Meters06": "claim-window-exponents/Meters06.lean",
 "Meters07": "claim-window-exponents/Meters07.lean",
 "Meters08": "claim-window-exponents/Meters08.lean",
 "Meters09": "claim-window-exponents/Meters09.lean",
 "Meters10": "claim-window-exponents/Meters10.lean",
 "Meters11": "claim-window-exponents/Meters11.lean",
 "Meters12": "claim-window-exponents/Meters12.lean",
 "Meters13": "claim-window-exponents/Meters13.lean",
 "Meters14": "claim-window-exponents/Meters14.lean",
 "Meters15": "claim-window-exponents/Meters15.lean",
 "Meters16": "claim-window-exponents/Meters16.lean",
 "Meters17": "claim-window-exponents/Meters17.lean",
 "Meters18": "claim-window-exponents/Meters18.lean",
 "Meters19": "claim-window-exponents/Meters19.lean",
 "Meters20": "claim-window-exponents/Meters20.lean",
 "OldEighteen": "claim-window-exponents/OldEighteen.lean",
 "OnlyEighteen": "claim-window-exponents/OnlyEighteen.lean",
 "LargeAddress": "claim-window-exponents/LargeAddress.lean",
 "ForcedDivisors": "claim-window-exponents/ForcedDivisors.lean",
 "TenFactors": "claim-window-exponents/TenFactors.lean",
 "Inherit": "claim-window-exponents/Inherit.lean",
 "ReaderResult": "claim-window-exponents/ReaderResult.lean",
 "AtHundred": "claim-window-hundred/AtHundred.lean",
 "Bounded": "claim-window-prefix/Bounded.lean",
 "RecordRows": "claim-window-prefix/RecordRows.lean",
 "StartingPoint": "claim-window-prefix/StartingPoint.lean",
 "NearMisses": "claim-window-prefix/NearMisses.lean",
 "Watch97": "claim-window-prefix/Watch97.lean",
 "Watch101": "claim-window-prefix/Watch101.lean",
 "Watch103": "claim-window-prefix/Watch103.lean",
 "Watch107": "claim-window-prefix/Watch107.lean",
 "FourCutoffs": "claim-window-prefix/FourCutoffs.lean",
 "AllNineteen": "claim-window-prefix/AllNineteen.lean"
}
MODULES=list(PRIOR)+"Turning TurnTables ThreeReadings EarlierCap Price71 Branches SameIndex ReadingBits TurnAudit".split()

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


def verify(skip_export=False,controls=False,*,inherited=None):
    modules,names,pinfile=MODULES,NAMES,"pins.json"
    files=json.loads((ROOT/pinfile).read_bytes())
    need(files==pins(modules),"Changed source bytes")
    print("Matched",len(files),"source files",flush=True)
    with tempfile.TemporaryDirectory(prefix="three-turns-") as tmp:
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
            if inherited is not None and m in PRIOR:
                need(digest(inherited/file)==files[file],"Different cached source "+file)
                shutil.copyfile(inherited/(m+".olean"),d/(m+".olean"))
                print("Reused from pinned pilot",m,flush=True)
                continue
            report=run("lean","-j1","-s65536","-DwarningAsError=true","-o",m+".olean",file)
            if m=="TurnAudit":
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
        if controls:
            local=d/"tests"
            local.mkdir()
            subprocess.run(["bash",str(ROOT/"controls.sh")],env=dict(env,TESTDIR=str(local)),
                           cwd=local,timeout=300,check=True,stdin=subprocess.DEVNULL)
        if skip_export:return result
        proof=d/"turn.ndjson"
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
    args=cli.parse_args()
    previous=ROOT/"replayed.json"
    old=json.loads(previous.read_bytes()) if previous.is_file() else None
    record=verify(args.compile_only,args.controls)
    if args.save:
        with args.save.open("x",encoding="utf-8") as out:
            json.dump(record,out,indent=2)
            out.write("\n")
    if old:
        need(all(old[k]==record[k] for k in ("sources","targets","axioms")),"Bundled record differs")
    if old and not args.compile_only:
        print("Same exported bytes as the bundled check:",old["export"]==record["export"])
    print("PASS",len(record["targets"]),"targets with",len(record.get("readers",[])),"export readers")
