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
NAMES="""Window.Exponents.row_part
Window.Exponents.column_part
Window.Exponents.shift
Window.Exponents.make
Window.Exponents.enlarge
Window.Exponents.project
Window.Exponents.observed
Window.Exponents.nil_safe
Window.Exponents.safe_push
Window.Exponents.keep
Window.Exponents.spread_ok
Window.Exponents.wide
Window.Exponents.light
Window.Exponents.bit_equiv
Window.Exponents.tight
Window.Exponents.pool_pos
Window.Exponents.pool_free
Window.Exponents.join_late
Window.Exponents.restore
Window.Exponents.masked
Window.Exponents.original_power
Window.Exponents.fake
Window.Exponents.round_trip
Window.Exponents.lifted
Window.Exponents.collide
Window.Exponents.in_tags
Window.Exponents.short_pair
Window.Exponents.short_exponent
Window.Exponents.distinction
Window.Exponents.too_short
Window.Exponents.read37
Window.Exponents.position37
Window.Exponents.pair37
Window.Exponents.read33
Window.Exponents.first_exp
Window.Exponents.first_pair
Window.Exponents.first_count
Window.Exponents.first_position
Window.Exponents.works
Window.Exponents.recover
Window.Exponents.reading
Window.Exponents.seven_again
Window.Exponents.difference
Window.Exponents.criterion
Window.Exponents.need_common
Window.Exponents.same_record
Window.Exponents.full_test
Window.Exponents.blind
Window.Exponents.row29_0
Window.Exponents.column29_0
Window.Exponents.safe29
Window.Exponents.row37_0
Window.Exponents.column37_0
Window.Exponents.safe37
Window.Exponents.row53_0
Window.Exponents.column53_0
Window.Exponents.safe53
Window.Exponents.row67_0
Window.Exponents.column67_0
Window.Exponents.safe67
Window.Exponents.row71_0
Window.Exponents.column71_0
Window.Exponents.safe71
Window.Exponents.row131_0
Window.Exponents.column131_0
Window.Exponents.safe131
Window.Exponents.row97_0
Window.Exponents.column97_0
Window.Exponents.safe97
Window.Exponents.row199_0
Window.Exponents.column199_0
Window.Exponents.safe199
Window.Exponents.row181_0
Window.Exponents.column181_0
Window.Exponents.safe181
Window.Exponents.row353_0
Window.Exponents.column353_0
Window.Exponents.safe353
Window.Exponents.row211_0
Window.Exponents.column211_0
Window.Exponents.safe211
Window.Exponents.row421_0
Window.Exponents.column421_0
Window.Exponents.safe421
Window.Exponents.row313_0
Window.Exponents.column313_0
Window.Exponents.safe313
Window.Exponents.row463_0
Window.Exponents.column463_0
Window.Exponents.safe463
Window.Exponents.row521_0
Window.Exponents.column521_0
Window.Exponents.safe521
Window.Exponents.row281_0
Window.Exponents.column281_0
Window.Exponents.safe281
Window.Exponents.row433_0
Window.Exponents.column433_0
Window.Exponents.safe433
Window.Exponents.row547_0
Window.Exponents.column547_0
Window.Exponents.safe547
Window.Exponents.row673_0
Window.Exponents.column673_0
Window.Exponents.safe673
Window.Exponents.row661_0
Window.Exponents.column661_0
Window.Exponents.safe661
Window.Exponents.row859_0
Window.Exponents.column859_0
Window.Exponents.safe859
Window.Exponents.row1009_0
Window.Exponents.column1009_0
Window.Exponents.safe1009
Window.Exponents.row881_0
Window.Exponents.column881_0
Window.Exponents.safe881
Window.Exponents.row577_0
Window.Exponents.column577_0
Window.Exponents.safe577
Window.Exponents.row1093_0
Window.Exponents.row1093_1024
Window.Exponents.column1093_0
Window.Exponents.safe1093
Window.Exponents.row937_0
Window.Exponents.column937_0
Window.Exponents.safe937
Window.Exponents.row2311_0
Window.Exponents.row2311_1024
Window.Exponents.row2311_2048
Window.Exponents.column2311_0
Window.Exponents.column2311_1024
Window.Exponents.safe2311
Window.Exponents.row1429_0
Window.Exponents.row1429_1024
Window.Exponents.column1429_0
Window.Exponents.safe1429
Window.Exponents.row3169_0
Window.Exponents.row3169_1024
Window.Exponents.row3169_2048
Window.Exponents.row3169_3072
Window.Exponents.column3169_0
Window.Exponents.column3169_1024
Window.Exponents.safe3169
Window.Exponents.row2003_0
Window.Exponents.row2003_1024
Window.Exponents.column2003_0
Window.Exponents.safe2003
Window.Exponents.row2017_0
Window.Exponents.row2017_1024
Window.Exponents.column2017_0
Window.Exponents.safe2017
Window.Exponents.row4993_0
Window.Exponents.row4993_1024
Window.Exponents.row4993_2048
Window.Exponents.row4993_3072
Window.Exponents.row4993_4096
Window.Exponents.column4993_0
Window.Exponents.safe4993
Window.Exponents.row8737_0
Window.Exponents.row8737_1024
Window.Exponents.row8737_2048
Window.Exponents.row8737_3072
Window.Exponents.row8737_4096
Window.Exponents.row8737_5120
Window.Exponents.row8737_6144
Window.Exponents.row8737_7168
Window.Exponents.row8737_8192
Window.Exponents.column8737_0
Window.Exponents.column8737_1024
Window.Exponents.column8737_2048
Window.Exponents.column8737_3072
Window.Exponents.column8737_4096
Window.Exponents.safe8737
Window.Exponents.safeSet0
Window.Exponents.starts
Window.Exponents.lift
Window.Exponents.actual
Window.Exponents.shrink
Window.Exponents.anchor
Window.Exponents.row193_0
Window.Exponents.column193_0
Window.Exponents.safe193
Window.Exponents.row449_0
Window.Exponents.column449_0
Window.Exponents.safe449
Window.Exponents.row1153_0
Window.Exponents.row1153_1024
Window.Exponents.column1153_0
Window.Exponents.safe1153
Window.Exponents.safeSet1
Window.Exponents.row271_0
Window.Exponents.column271_0
Window.Exponents.safe271
Window.Exponents.row811_0
Window.Exponents.column811_0
Window.Exponents.safe811
Window.Exponents.row757_0
Window.Exponents.column757_0
Window.Exponents.safe757
Window.Exponents.row2377_0
Window.Exponents.row2377_1024
Window.Exponents.row2377_2048
Window.Exponents.column2377_0
Window.Exponents.column2377_1024
Window.Exponents.safe2377
Window.Exponents.row3511_0
Window.Exponents.row3511_1024
Window.Exponents.row3511_2048
Window.Exponents.row3511_3072
Window.Exponents.column3511_0
Window.Exponents.column3511_1024
Window.Exponents.safe3511
Window.Exponents.safeSet2
Window.Exponents.row101_0
Window.Exponents.column101_0
Window.Exponents.safe101
Window.Exponents.row251_0
Window.Exponents.column251_0
Window.Exponents.safe251
Window.Exponents.row401_0
Window.Exponents.column401_0
Window.Exponents.safe401
Window.Exponents.row701_0
Window.Exponents.column701_0
Window.Exponents.safe701
Window.Exponents.row1051_0
Window.Exponents.row1051_1024
Window.Exponents.column1051_0
Window.Exponents.safe1051
Window.Exponents.row2801_0
Window.Exponents.row2801_1024
Window.Exponents.row2801_2048
Window.Exponents.column2801_0
Window.Exponents.column2801_1024
Window.Exponents.safe2801
Window.Exponents.row4801_0
Window.Exponents.row4801_1024
Window.Exponents.row4801_2048
Window.Exponents.row4801_3072
Window.Exponents.row4801_4096
Window.Exponents.column4801_0
Window.Exponents.column4801_1024
Window.Exponents.safe4801
Window.Exponents.safeSet3
Window.Exponents.row103_0
Window.Exponents.column103_0
Window.Exponents.safe103
Window.Exponents.row137_0
Window.Exponents.column137_0
Window.Exponents.safe137
Window.Exponents.row239_0
Window.Exponents.column239_0
Window.Exponents.safe239
Window.Exponents.row307_0
Window.Exponents.column307_0
Window.Exponents.safe307
Window.Exponents.row443_0
Window.Exponents.column443_0
Window.Exponents.safe443
Window.Exponents.row613_0
Window.Exponents.column613_0
Window.Exponents.safe613
Window.Exponents.row919_0
Window.Exponents.column919_0
Window.Exponents.safe919
Window.Exponents.row953_0
Window.Exponents.column953_0
Window.Exponents.safe953
Window.Exponents.row1021_0
Window.Exponents.column1021_0
Window.Exponents.safe1021
Window.Exponents.row1123_0
Window.Exponents.row1123_1024
Window.Exponents.column1123_0
Window.Exponents.column1123_1024
Window.Exponents.safe1123
Window.Exponents.row2857_0
Window.Exponents.row2857_1024
Window.Exponents.row2857_2048
Window.Exponents.column2857_0
Window.Exponents.safe2857
Window.Exponents.safeSet4
Window.Exponents.row571_0
Window.Exponents.column571_0
Window.Exponents.safe571
Window.Exponents.row419_0
Window.Exponents.column419_0
Window.Exponents.safe419
Window.Exponents.row647_0
Window.Exponents.column647_0
Window.Exponents.safe647
Window.Exponents.row761_0
Window.Exponents.column761_0
Window.Exponents.safe761
Window.Exponents.row1217_0
Window.Exponents.row1217_1024
Window.Exponents.column1217_0
Window.Exponents.safe1217
Window.Exponents.row1483_0
Window.Exponents.row1483_1024
Window.Exponents.column1483_0
Window.Exponents.column1483_1024
Window.Exponents.safe1483
Window.Exponents.row1901_0
Window.Exponents.row1901_1024
Window.Exponents.column1901_0
Window.Exponents.column1901_1024
Window.Exponents.safe1901
Window.Exponents.row2927_0
Window.Exponents.row2927_1024
Window.Exponents.row2927_2048
Window.Exponents.column2927_0
Window.Exponents.column2927_1024
Window.Exponents.safe2927
Window.Exponents.row2129_0
Window.Exponents.row2129_1024
Window.Exponents.row2129_2048
Window.Exponents.column2129_0
Window.Exponents.safe2129
Window.Exponents.safeSet5
Window.Exponents.row47_0
Window.Exponents.column47_0
Window.Exponents.safe47
Window.Exponents.row139_0
Window.Exponents.column139_0
Window.Exponents.safe139
Window.Exponents.row277_0
Window.Exponents.column277_0
Window.Exponents.safe277
Window.Exponents.row599_0
Window.Exponents.column599_0
Window.Exponents.safe599
Window.Exponents.row691_0
Window.Exponents.column691_0
Window.Exponents.safe691
Window.Exponents.row967_0
Window.Exponents.column967_0
Window.Exponents.safe967
Window.Exponents.row829_0
Window.Exponents.column829_0
Window.Exponents.safe829
Window.Exponents.row1289_0
Window.Exponents.row1289_1024
Window.Exponents.column1289_0
Window.Exponents.safe1289
Window.Exponents.row1013_0
Window.Exponents.column1013_0
Window.Exponents.safe1013
Window.Exponents.row1151_0
Window.Exponents.row1151_1024
Window.Exponents.column1151_0
Window.Exponents.safe1151
Window.Exponents.row2531_0
Window.Exponents.row2531_1024
Window.Exponents.row2531_2048
Window.Exponents.column2531_0
Window.Exponents.column2531_1024
Window.Exponents.column2531_2048
Window.Exponents.safe2531
Window.Exponents.safeSet6
Window.Exponents.row59_0
Window.Exponents.column59_0
Window.Exponents.safe59
Window.Exponents.row233_0
Window.Exponents.column233_0
Window.Exponents.safe233
Window.Exponents.row349_0
Window.Exponents.column349_0
Window.Exponents.safe349
Window.Exponents.row523_0
Window.Exponents.column523_0
Window.Exponents.safe523
Window.Exponents.row929_0
Window.Exponents.column929_0
Window.Exponents.safe929
Window.Exponents.row1451_0
Window.Exponents.row1451_1024
Window.Exponents.column1451_0
Window.Exponents.column1451_1024
Window.Exponents.safe1451
Window.Exponents.row1567_0
Window.Exponents.row1567_1024
Window.Exponents.column1567_0
Window.Exponents.safe1567
Window.Exponents.row1741_0
Window.Exponents.row1741_1024
Window.Exponents.column1741_0
Window.Exponents.column1741_1024
Window.Exponents.safe1741
Window.Exponents.row2437_0
Window.Exponents.row2437_1024
Window.Exponents.row2437_2048
Window.Exponents.column2437_0
Window.Exponents.column2437_1024
Window.Exponents.column2437_2048
Window.Exponents.safe2437
Window.Exponents.row3307_0
Window.Exponents.row3307_1024
Window.Exponents.row3307_2048
Window.Exponents.row3307_3072
Window.Exponents.column3307_0
Window.Exponents.column3307_1024
Window.Exponents.column3307_2048
Window.Exponents.column3307_3072
Window.Exponents.safe3307
Window.Exponents.row9281_0
Window.Exponents.row9281_1024
Window.Exponents.row9281_2048
Window.Exponents.row9281_3072
Window.Exponents.row9281_4096
Window.Exponents.row9281_5120
Window.Exponents.row9281_6144
Window.Exponents.row9281_7168
Window.Exponents.row9281_8192
Window.Exponents.row9281_9216
Window.Exponents.column9281_0
Window.Exponents.column9281_1024
Window.Exponents.safe9281
Window.Exponents.safeSet7
Window.Exponents.row311_0
Window.Exponents.column311_0
Window.Exponents.safe311
Window.Exponents.row373_0
Window.Exponents.column373_0
Window.Exponents.safe373
Window.Exponents.row1303_0
Window.Exponents.row1303_1024
Window.Exponents.column1303_0
Window.Exponents.safe1303
Window.Exponents.row1117_0
Window.Exponents.row1117_1024
Window.Exponents.column1117_0
Window.Exponents.column1117_1024
Window.Exponents.safe1117
Window.Exponents.row1489_0
Window.Exponents.row1489_1024
Window.Exponents.column1489_0
Window.Exponents.safe1489
Window.Exponents.row1861_0
Window.Exponents.row1861_1024
Window.Exponents.column1861_0
Window.Exponents.column1861_1024
Window.Exponents.safe1861
Window.Exponents.row2729_0
Window.Exponents.row2729_1024
Window.Exponents.row2729_2048
Window.Exponents.column2729_0
Window.Exponents.column2729_1024
Window.Exponents.safe2729
Window.Exponents.row3907_0
Window.Exponents.row3907_1024
Window.Exponents.row3907_2048
Window.Exponents.row3907_3072
Window.Exponents.column3907_0
Window.Exponents.column3907_1024
Window.Exponents.column3907_2048
Window.Exponents.column3907_3072
Window.Exponents.safe3907
Window.Exponents.row2357_0
Window.Exponents.row2357_1024
Window.Exponents.row2357_2048
Window.Exponents.column2357_0
Window.Exponents.column2357_1024
Window.Exponents.column2357_2048
Window.Exponents.safe2357
Window.Exponents.row2791_0
Window.Exponents.row2791_1024
Window.Exponents.row2791_2048
Window.Exponents.column2791_0
Window.Exponents.safe2791
Window.Exponents.safeSet8
Window.Exponents.by_stage
Window.Exponents.stage1
Window.Exponents.stage2
Window.Exponents.stage3
Window.Exponents.stage4
Window.Exponents.stage5
Window.Exponents.stage6
Window.Exponents.stage7
Window.Exponents.stage8
Window.Exponents.sixteen_period
Window.Exponents.thirty_two_period
Window.Exponents.full
Window.Exponents.small_power
Window.Exponents.visible
Window.Exponents.screen_iff
Window.Exponents.exact_residues
Window.Exponents.list_of_residues
Window.Exponents.all_rows
Window.Exponents.ordinary
Window.Exponents.small_period
Window.Exponents.later
Window.Exponents.width_eq
Window.Exponents.prices
Window.Exponents.rising
Window.Exponents.capacity
Window.Exponents.greater
Window.Exponents.bits_at
Window.Exponents.trillions
Window.Exponents.only_33
Window.Exponents.bytes
Window.Exponents.forces
Window.Exponents.hit_dichotomy
Window.Exponents.gap
Window.Exponents.all_prime_powers
Window.Exponents.leftover
Window.Exponents.far_cofactor
Window.Exponents.missing_band
Window.Exponents.ten_left
Window.Exponents.exact_quotient
Window.Exponents.ten
Window.Exponents.tight_for_screen
Window.Exponents.if_divides
Window.Exponents.add_offset
Window.Exponents.bad_row
Window.Exponents.late_screen
Window.Exponents.main
Window.Exponents.direct
Window.Exponents.all_costs
Window.Exponents.full_contract
Window.Exponents.shared_errors
Window.Exponents.one_label""".split()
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
 "OneResidue": "claim-window-inside/OneResidue.lean"
}
MODULES=list(PRIOR)+"RowMask Repeats Copies JointReader Smallest WhatCounts Meters00 Meters01 Meters02 Meters03 Meters04 Lifting Anchor16 Meters05 Meters06 Meters07 Meters08 Meters09 Meters10 Meters11 Meters12 Meters13 Meters14 Meters15 Meters16 Meters17 Meters18 Meters19 Meters20 OldEighteen OnlyEighteen LargeAddress ForcedDivisors TenFactors Inherit ReaderResult ExponentsAudit FinalAudit".split()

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


def verify(skip_export=False,controls=False):
    modules,names,pinfile=MODULES,NAMES,"final-pins.json"
    files=json.loads((ROOT/pinfile).read_bytes())
    need(files==pins(modules),"Changed source bytes")
    print("Matched",len(files),"source files",flush=True)
    with tempfile.TemporaryDirectory(prefix="exponents-") as tmp:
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
            report=run("lean","-j1","-s65536","-DwarningAsError=true","-o",m+".olean",file)
            if m in ("ExponentsAudit","FinalAudit"):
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
        proof=d/"exponents.ndjson"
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
