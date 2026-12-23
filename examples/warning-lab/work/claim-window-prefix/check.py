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
NAMES="""Window.Prefix.prime_key
Window.Prefix.fits_mono
Window.Prefix.actual_fits
Window.Prefix.row_exists
Window.Prefix.assemble
Window.Prefix.keep_binary
Window.Prefix.above_row
Window.Prefix.odd_row
Window.Prefix.common_row
Window.Prefix.shared_iff
Window.Prefix.real_label
Window.Prefix.roll
Window.Prefix.fermat
Window.Prefix.offset
Window.Prefix.join
Window.Prefix.slot_necessary
Window.Prefix.slots_iff
Window.Prefix.upper
Window.Prefix.via
Window.Prefix.smaller
Window.Prefix.measured
Window.Prefix.panels
Window.Prefix.candidates
Window.Prefix.reject_all
Window.Prefix.meter_step
Window.Prefix.panel_step
Window.Prefix.start
Window.Prefix.lower1
Window.Prefix.lower2
Window.Prefix.lower3
Window.Prefix.lower4
Window.Prefix.lower5
Window.Prefix.lower6
Window.Prefix.lower7
Window.Prefix.lower8
Window.Prefix.up1
Window.Prefix.up2
Window.Prefix.up3
Window.Prefix.up4
Window.Prefix.up5
Window.Prefix.up6
Window.Prefix.up7
Window.Prefix.up8
Window.Prefix.up9
Window.Prefix.up10
Window.Prefix.up11
Window.Prefix.up12
Window.Prefix.up13
Window.Prefix.up14
Window.Prefix.up15
Window.Prefix.up16
Window.Prefix.upto96
Window.Prefix.at96
Window.Prefix.cover_prime
Window.Prefix.from_index
Window.Prefix.good_rows
Window.Prefix.recovered
Window.Prefix.missing
Window.Prefix.price
Window.Prefix.relevant97
Window.Prefix.cycles97
Window.Prefix.missing97
Window.Prefix.residue97
Window.Prefix.short97
Window.Prefix.relevant101
Window.Prefix.cycles101
Window.Prefix.missing101
Window.Prefix.residue101
Window.Prefix.short101
Window.Prefix.relevant103
Window.Prefix.cycles103
Window.Prefix.missing103
Window.Prefix.residue103
Window.Prefix.short103
Window.Prefix.relevant107
Window.Prefix.cycles107
Window.Prefix.missing107
Window.Prefix.residue107
Window.Prefix.short107
Window.Prefix.slab1553_0
Window.Prefix.safe1553
Window.Prefix.slab6791_0
Window.Prefix.slab6791_4096
Window.Prefix.safe6791
Window.Prefix.slab8537_0
Window.Prefix.slab8537_4096
Window.Prefix.slab8537_8192
Window.Prefix.safe8537
Window.Prefix.slab8731_0
Window.Prefix.slab8731_4096
Window.Prefix.slab8731_8192
Window.Prefix.safe8731
Window.Prefix.legal97
Window.Prefix.blocks97
Window.Prefix.slab607_0
Window.Prefix.safe607
Window.Prefix.slab809_0
Window.Prefix.safe809
Window.Prefix.slab1213_0
Window.Prefix.safe1213
Window.Prefix.slab3637_0
Window.Prefix.safe3637
Window.Prefix.slab4243_0
Window.Prefix.slab4243_4096
Window.Prefix.safe4243
Window.Prefix.slab5051_0
Window.Prefix.slab5051_4096
Window.Prefix.safe5051
Window.Prefix.slab5657_0
Window.Prefix.slab5657_4096
Window.Prefix.safe5657
Window.Prefix.slab6263_0
Window.Prefix.slab6263_4096
Window.Prefix.safe6263
Window.Prefix.slab6869_0
Window.Prefix.slab6869_4096
Window.Prefix.safe6869
Window.Prefix.slab7879_0
Window.Prefix.slab7879_4096
Window.Prefix.safe7879
Window.Prefix.slab8081_0
Window.Prefix.slab8081_4096
Window.Prefix.safe8081
Window.Prefix.slab9091_0
Window.Prefix.slab9091_4096
Window.Prefix.slab9091_8192
Window.Prefix.safe9091
Window.Prefix.slab9293_0
Window.Prefix.slab9293_4096
Window.Prefix.slab9293_8192
Window.Prefix.safe9293
Window.Prefix.slab9697_0
Window.Prefix.slab9697_4096
Window.Prefix.slab9697_8192
Window.Prefix.safe9697
Window.Prefix.slab10303_0
Window.Prefix.slab10303_4096
Window.Prefix.slab10303_8192
Window.Prefix.safe10303
Window.Prefix.slab10909_0
Window.Prefix.slab10909_4096
Window.Prefix.slab10909_8192
Window.Prefix.safe10909
Window.Prefix.slab11717_0
Window.Prefix.slab11717_4096
Window.Prefix.slab11717_8192
Window.Prefix.safe11717
Window.Prefix.legal101
Window.Prefix.blocks101
Window.Prefix.slab619_0
Window.Prefix.safe619
Window.Prefix.slab1031_0
Window.Prefix.safe1031
Window.Prefix.slab1237_0
Window.Prefix.safe1237
Window.Prefix.slab2267_0
Window.Prefix.safe2267
Window.Prefix.slab2473_0
Window.Prefix.safe2473
Window.Prefix.slab3709_0
Window.Prefix.safe3709
Window.Prefix.slab4327_0
Window.Prefix.slab4327_4096
Window.Prefix.safe4327
Window.Prefix.slab5563_0
Window.Prefix.slab5563_4096
Window.Prefix.safe5563
Window.Prefix.slab7211_0
Window.Prefix.slab7211_4096
Window.Prefix.safe7211
Window.Prefix.slab7417_0
Window.Prefix.slab7417_4096
Window.Prefix.safe7417
Window.Prefix.slab7829_0
Window.Prefix.slab7829_4096
Window.Prefix.safe7829
Window.Prefix.slab8447_0
Window.Prefix.slab8447_4096
Window.Prefix.slab8447_8192
Window.Prefix.safe8447
Window.Prefix.slab10301_0
Window.Prefix.slab10301_4096
Window.Prefix.slab10301_8192
Window.Prefix.safe10301
Window.Prefix.slab11743_0
Window.Prefix.slab11743_4096
Window.Prefix.slab11743_8192
Window.Prefix.safe11743
Window.Prefix.slab12979_0
Window.Prefix.slab12979_4096
Window.Prefix.slab12979_8192
Window.Prefix.slab12979_12288
Window.Prefix.safe12979
Window.Prefix.slab13597_0
Window.Prefix.slab13597_4096
Window.Prefix.slab13597_8192
Window.Prefix.slab13597_12288
Window.Prefix.safe13597
Window.Prefix.slab14009_0
Window.Prefix.slab14009_4096
Window.Prefix.slab14009_8192
Window.Prefix.slab14009_12288
Window.Prefix.safe14009
Window.Prefix.slab14627_0
Window.Prefix.slab14627_4096
Window.Prefix.slab14627_8192
Window.Prefix.slab14627_12288
Window.Prefix.safe14627
Window.Prefix.slab15451_0
Window.Prefix.slab15451_4096
Window.Prefix.slab15451_8192
Window.Prefix.slab15451_12288
Window.Prefix.safe15451
Window.Prefix.legal103
Window.Prefix.blocks103
Window.Prefix.slab643_0
Window.Prefix.safe643
Window.Prefix.slab857_0
Window.Prefix.safe857
Window.Prefix.slab1499_0
Window.Prefix.safe1499
Window.Prefix.slab2141_0
Window.Prefix.safe2141
Window.Prefix.slab3853_0
Window.Prefix.safe3853
Window.Prefix.slab5351_0
Window.Prefix.slab5351_4096
Window.Prefix.safe5351
Window.Prefix.slab5779_0
Window.Prefix.slab5779_4096
Window.Prefix.safe5779
Window.Prefix.slab6421_0
Window.Prefix.slab6421_4096
Window.Prefix.safe6421
Window.Prefix.slab7919_0
Window.Prefix.slab7919_4096
Window.Prefix.safe7919
Window.Prefix.slab9203_0
Window.Prefix.slab9203_4096
Window.Prefix.slab9203_8192
Window.Prefix.safe9203
Window.Prefix.slab9631_0
Window.Prefix.slab9631_4096
Window.Prefix.slab9631_8192
Window.Prefix.safe9631
Window.Prefix.slab10273_0
Window.Prefix.slab10273_4096
Window.Prefix.slab10273_8192
Window.Prefix.safe10273
Window.Prefix.slab10487_0
Window.Prefix.slab10487_4096
Window.Prefix.slab10487_8192
Window.Prefix.safe10487
Window.Prefix.slab12413_0
Window.Prefix.slab12413_4096
Window.Prefix.slab12413_8192
Window.Prefix.slab12413_12288
Window.Prefix.safe12413
Window.Prefix.slab12841_0
Window.Prefix.slab12841_4096
Window.Prefix.slab12841_8192
Window.Prefix.slab12841_12288
Window.Prefix.safe12841
Window.Prefix.slab13697_0
Window.Prefix.slab13697_4096
Window.Prefix.slab13697_8192
Window.Prefix.slab13697_12288
Window.Prefix.safe13697
Window.Prefix.slab14767_0
Window.Prefix.slab14767_4096
Window.Prefix.slab14767_8192
Window.Prefix.slab14767_12288
Window.Prefix.safe14767
Window.Prefix.slab16693_0
Window.Prefix.slab16693_4096
Window.Prefix.slab16693_8192
Window.Prefix.slab16693_12288
Window.Prefix.slab16693_16384
Window.Prefix.safe16693
Window.Prefix.slab17977_0
Window.Prefix.slab17977_4096
Window.Prefix.slab17977_8192
Window.Prefix.slab17977_12288
Window.Prefix.slab17977_16384
Window.Prefix.safe17977
Window.Prefix.legal107
Window.Prefix.blocks107
Window.Prefix.period97
Window.Prefix.more97
Window.Prefix.full97
Window.Prefix.tail97
Window.Prefix.left97
Window.Prefix.closed97
Window.Prefix.at_price97
Window.Prefix.period101
Window.Prefix.more101
Window.Prefix.full101
Window.Prefix.tail101
Window.Prefix.left101
Window.Prefix.closed101
Window.Prefix.at_price101
Window.Prefix.period103
Window.Prefix.more103
Window.Prefix.full103
Window.Prefix.tail103
Window.Prefix.left103
Window.Prefix.closed103
Window.Prefix.at_price103
Window.Prefix.period107
Window.Prefix.more107
Window.Prefix.full107
Window.Prefix.tail107
Window.Prefix.left107
Window.Prefix.closed107
Window.Prefix.at_price107
Window.Prefix.conditional101
Window.Prefix.plateau
Window.Prefix.later_copy
Window.Prefix.old_rows
Window.Prefix.eighteen
Window.Prefix.all_labels
Window.Prefix.list97
Window.Prefix.list103
Window.Prefix.list107
Window.Prefix.only14
Window.Prefix.across
Window.Prefix.list101
Window.Prefix.different101
Window.Prefix.odd_bank
Window.Prefix.combined
Window.Prefix.same_budget
Window.Prefix.quiet_iff
Window.Prefix.on_path
Window.Prefix.first_label
Window.Prefix.split_budget
Window.Prefix.counts_hit
Window.Prefix.counts_echo
Window.Prefix.begun
Window.Prefix.price_growth
Window.Prefix.surplus
Window.Prefix.budget_front
Window.Prefix.spaced
Window.Prefix.jump_pos
Window.Prefix.track
Window.Prefix.bucket
Window.Prefix.few
Window.Prefix.logarithmic
Window.Prefix.too_fast
Window.Prefix.rate_law
Window.Prefix.with_digits
Window.Prefix.critical
Window.Prefix.read_with_digits
Window.Prefix.sharp107
Window.Prefix.nineteen_with_length
Window.Prefix.eighteen_with_length
Window.Prefix.one_fifteenth
Window.Prefix.true_count
Window.Prefix.true_sixteen
Window.Prefix.tight101
Window.Prefix.tight103
Window.Prefix.tight107
Window.Prefix.exact
Window.Prefix.hit_eq
Window.Prefix.hit_record
Window.Prefix.through107
Window.Prefix.only33
Window.Prefix.constants16
Window.Prefix.longer
Window.Prefix.next_lap
Window.Prefix.same_band
Window.Prefix.countAt_eq
Window.Prefix.first_sixteen
Window.Prefix.same_primes
Window.Prefix.all_splits
Window.Prefix.count_length
Window.Prefix.fooled
Window.Prefix.fixed_row
Window.Prefix.thirty
Window.Prefix.impossible
Window.Prefix.at4200
Window.Prefix.actual_4200
Window.Prefix.price4200""".split()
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
 "FalseAlarms": "claim-window-shorter/FalseAlarms.lean",
 "SmallSteps": "claim-window-shorter/SmallSteps.lean",
 "LeadingDigits": "claim-window-shorter/LeadingDigits.lean",
 "OddCycle": "claim-window-growing/OddCycle.lean",
 "TwoIntervals": "claim-window-growing/TwoIntervals.lean",
 "MovingWindow": "claim-window-growing/MovingWindow.lean",
 "ExactOne": "claim-window-growing/ExactOne.lean",
 "CenterShift": "claim-window-tilt/CenterShift.lean",
 "ToCount": "claim-window-tilt/ToCount.lean",
 "FirstTerms": "claim-window-tilt/FirstTerms.lean",
 "TurnAt": "claim-window-tilt/TurnAt.lean",
 "CoefficientBound": "claim-window-tilt/CoefficientBound.lean",
 "TailControl": "claim-window-tilt/TailControl.lean",
 "Direction": "claim-window-tilt/Direction.lean",
 "CenterWindow": "claim-window-growing/CenterWindow.lean",
 "Fourth": "claim-window-growing/Fourth.lean",
 "LockedCenter": "claim-window-growing/LockedCenter.lean",
 "LowGuard": "claim-window-growing/LowGuard.lean",
 "SharedBudget": "claim-window-growing/SharedBudget.lean"
}
MODULES=list(PRIOR)+"RowAssembly PrimeStep Bounded StartingPoint RecordRows NearMisses Watch97 Watch101 Watch103 Watch107 FourCutoffs AllNineteen Ends Spacing FewPerBand RateLaw RunBound PrefixAudit Seventeenth ShowAudit".split()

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
    modules,names,pinfile=MODULES,NAMES,"final-pins.json"
    files=json.loads((ROOT/pinfile).read_bytes())
    need(files==pins(modules),"Changed source bytes")
    print("Matched",len(files),"source files",flush=True)
    with tempfile.TemporaryDirectory(prefix="prefix-") as tmp:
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
            if m in ("PrefixAudit","ShowAudit"):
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
        proof=d/"prefix.ndjson"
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
    previous=ROOT/"final-replay.json"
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
