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
NAMES="""Window.Hundred.high_digit
Window.Hundred.next_digit
Window.Hundred.fits
Window.Hundred.whole
Window.Hundred.one_step
Window.Hundred.top
Window.Hundred.read_block
Window.Hundred.hit_test
Window.Hundred.empty
Window.Hundred.include_one
Window.Hundred.all_pass
Window.Hundred.extend
Window.Hundred.carry
Window.Hundred.slab149_0
Window.Hundred.safe149
Window.Hundred.slab593_0
Window.Hundred.safe593
Window.Hundred.slab1259_0
Window.Hundred.safe1259
Window.Hundred.slab1777_0
Window.Hundred.safe1777
Window.Hundred.slab1999_0
Window.Hundred.safe1999
Window.Hundred.slab2591_0
Window.Hundred.safe2591
Window.Hundred.slab2887_0
Window.Hundred.safe2887
Window.Hundred.slab3109_0
Window.Hundred.safe3109
Window.Hundred.slab3257_0
Window.Hundred.safe3257
Window.Hundred.slab3701_0
Window.Hundred.safe3701
Window.Hundred.set1
Window.Hundred.paid1
Window.Hundred.hop1
Window.Hundred.slab83_0
Window.Hundred.safe83
Window.Hundred.slab739_0
Window.Hundred.safe739
Window.Hundred.slab821_0
Window.Hundred.safe821
Window.Hundred.slab1231_0
Window.Hundred.safe1231
Window.Hundred.slab1559_0
Window.Hundred.safe1559
Window.Hundred.slab1723_0
Window.Hundred.safe1723
Window.Hundred.slab2297_0
Window.Hundred.safe2297
Window.Hundred.slab2543_0
Window.Hundred.safe2543
Window.Hundred.slab2789_0
Window.Hundred.safe2789
Window.Hundred.slab5659_0
Window.Hundred.slab5659_4096
Window.Hundred.safe5659
Window.Hundred.slab9349_0
Window.Hundred.slab9349_4096
Window.Hundred.slab9349_8192
Window.Hundred.safe9349
Window.Hundred.set2
Window.Hundred.paid2
Window.Hundred.hop2
Window.Hundred.slab173_0
Window.Hundred.safe173
Window.Hundred.slab947_0
Window.Hundred.safe947
Window.Hundred.slab1291_0
Window.Hundred.safe1291
Window.Hundred.slab1549_0
Window.Hundred.safe1549
Window.Hundred.slab1721_0
Window.Hundred.safe1721
Window.Hundred.slab1979_0
Window.Hundred.safe1979
Window.Hundred.slab2237_0
Window.Hundred.safe2237
Window.Hundred.slab3011_0
Window.Hundred.safe3011
Window.Hundred.slab3527_0
Window.Hundred.safe3527
Window.Hundred.slab4129_0
Window.Hundred.slab4129_4096
Window.Hundred.safe4129
Window.Hundred.set3
Window.Hundred.paid3
Window.Hundred.hop3
Window.Hundred.slab283_0
Window.Hundred.safe283
Window.Hundred.slab659_0
Window.Hundred.safe659
Window.Hundred.slab941_0
Window.Hundred.safe941
Window.Hundred.slab1129_0
Window.Hundred.safe1129
Window.Hundred.slab1223_0
Window.Hundred.safe1223
Window.Hundred.slab1787_0
Window.Hundred.safe1787
Window.Hundred.slab2069_0
Window.Hundred.safe2069
Window.Hundred.slab2351_0
Window.Hundred.safe2351
Window.Hundred.slab4231_0
Window.Hundred.slab4231_4096
Window.Hundred.safe4231
Window.Hundred.slab5171_0
Window.Hundred.slab5171_4096
Window.Hundred.safe5171
Window.Hundred.slab5923_0
Window.Hundred.slab5923_4096
Window.Hundred.safe5923
Window.Hundred.slab6581_0
Window.Hundred.slab6581_4096
Window.Hundred.safe6581
Window.Hundred.set4
Window.Hundred.paid4
Window.Hundred.hop4
Window.Hundred.slab491_0
Window.Hundred.safe491
Window.Hundred.slab883_0
Window.Hundred.safe883
Window.Hundred.slab1471_0
Window.Hundred.safe1471
Window.Hundred.slab2647_0
Window.Hundred.safe2647
Window.Hundred.slab2843_0
Window.Hundred.safe2843
Window.Hundred.slab3137_0
Window.Hundred.safe3137
Window.Hundred.set5
Window.Hundred.paid5
Window.Hundred.hop5
Window.Hundred.slab107_0
Window.Hundred.safe107
Window.Hundred.slab743_0
Window.Hundred.safe743
Window.Hundred.slab1061_0
Window.Hundred.safe1061
Window.Hundred.slab1697_0
Window.Hundred.safe1697
Window.Hundred.slab2333_0
Window.Hundred.safe2333
Window.Hundred.slab2969_0
Window.Hundred.safe2969
Window.Hundred.slab3499_0
Window.Hundred.safe3499
Window.Hundred.slab4877_0
Window.Hundred.slab4877_4096
Window.Hundred.safe4877
Window.Hundred.slab7951_0
Window.Hundred.slab7951_4096
Window.Hundred.safe7951
Window.Hundred.slab9011_0
Window.Hundred.slab9011_4096
Window.Hundred.slab9011_8192
Window.Hundred.safe9011
Window.Hundred.set6
Window.Hundred.paid6
Window.Hundred.hop6
Window.Hundred.slab709_0
Window.Hundred.safe709
Window.Hundred.slab827_0
Window.Hundred.safe827
Window.Hundred.slab1063_0
Window.Hundred.safe1063
Window.Hundred.slab1181_0
Window.Hundred.safe1181
Window.Hundred.slab1889_0
Window.Hundred.safe1889
Window.Hundred.slab2243_0
Window.Hundred.safe2243
Window.Hundred.slab3187_0
Window.Hundred.safe3187
Window.Hundred.slab3659_0
Window.Hundred.safe3659
Window.Hundred.slab4013_0
Window.Hundred.safe4013
Window.Hundred.slab5783_0
Window.Hundred.slab5783_4096
Window.Hundred.safe5783
Window.Hundred.slab6491_0
Window.Hundred.slab6491_4096
Window.Hundred.safe6491
Window.Hundred.set7
Window.Hundred.paid7
Window.Hundred.hop7
Window.Hundred.slab367_0
Window.Hundred.safe367
Window.Hundred.slab733_0
Window.Hundred.safe733
Window.Hundred.slab977_0
Window.Hundred.safe977
Window.Hundred.slab1709_0
Window.Hundred.safe1709
Window.Hundred.slab2441_0
Window.Hundred.safe2441
Window.Hundred.slab3539_0
Window.Hundred.safe3539
Window.Hundred.slab4027_0
Window.Hundred.safe4027
Window.Hundred.slab4759_0
Window.Hundred.slab4759_4096
Window.Hundred.safe4759
Window.Hundred.slab5857_0
Window.Hundred.slab5857_4096
Window.Hundred.safe5857
Window.Hundred.slab6833_0
Window.Hundred.slab6833_4096
Window.Hundred.safe6833
Window.Hundred.slab8053_0
Window.Hundred.slab8053_4096
Window.Hundred.safe8053
Window.Hundred.set8
Window.Hundred.paid8
Window.Hundred.hop8
Window.Hundred.slab641_0
Window.Hundred.safe641
Window.Hundred.slab1409_0
Window.Hundred.safe1409
Window.Hundred.slab3457_0
Window.Hundred.safe3457
Window.Hundred.slab7297_0
Window.Hundred.slab7297_4096
Window.Hundred.safe7297
Window.Hundred.slab9857_0
Window.Hundred.slab9857_4096
Window.Hundred.slab9857_8192
Window.Hundred.safe9857
Window.Hundred.set9
Window.Hundred.paid9
Window.Hundred.hop9
Window.Hundred.slab1609_0
Window.Hundred.safe1609
Window.Hundred.slab1877_0
Window.Hundred.safe1877
Window.Hundred.slab2011_0
Window.Hundred.safe2011
Window.Hundred.slab3083_0
Window.Hundred.safe3083
Window.Hundred.slab4289_0
Window.Hundred.slab4289_4096
Window.Hundred.safe4289
Window.Hundred.slab4691_0
Window.Hundred.slab4691_4096
Window.Hundred.safe4691
Window.Hundred.slab5227_0
Window.Hundred.slab5227_4096
Window.Hundred.safe5227
Window.Hundred.slab6299_0
Window.Hundred.slab6299_4096
Window.Hundred.safe6299
Window.Hundred.slab6701_0
Window.Hundred.slab6701_4096
Window.Hundred.safe6701
Window.Hundred.slab8443_0
Window.Hundred.slab8443_4096
Window.Hundred.slab8443_8192
Window.Hundred.safe8443
Window.Hundred.set10
Window.Hundred.paid10
Window.Hundred.hop10
Window.Hundred.slab853_0
Window.Hundred.safe853
Window.Hundred.slab1279_0
Window.Hundred.safe1279
Window.Hundred.slab1847_0
Window.Hundred.safe1847
Window.Hundred.slab2273_0
Window.Hundred.safe2273
Window.Hundred.slab2557_0
Window.Hundred.safe2557
Window.Hundred.slab2699_0
Window.Hundred.safe2699
Window.Hundred.slab4261_0
Window.Hundred.slab4261_4096
Window.Hundred.safe4261
Window.Hundred.slab6959_0
Window.Hundred.slab6959_4096
Window.Hundred.safe6959
Window.Hundred.slab7669_0
Window.Hundred.slab7669_4096
Window.Hundred.safe7669
Window.Hundred.slab8663_0
Window.Hundred.slab8663_4096
Window.Hundred.slab8663_8192
Window.Hundred.safe8663
Window.Hundred.slab12497_0
Window.Hundred.slab12497_4096
Window.Hundred.slab12497_8192
Window.Hundred.slab12497_12288
Window.Hundred.safe12497
Window.Hundred.set11
Window.Hundred.paid11
Window.Hundred.hop11
Window.Hundred.slab293_0
Window.Hundred.safe293
Window.Hundred.slab439_0
Window.Hundred.safe439
Window.Hundred.slab877_0
Window.Hundred.safe877
Window.Hundred.slab1607_0
Window.Hundred.safe1607
Window.Hundred.slab1753_0
Window.Hundred.safe1753
Window.Hundred.slab3067_0
Window.Hundred.safe3067
Window.Hundred.slab3797_0
Window.Hundred.safe3797
Window.Hundred.slab5987_0
Window.Hundred.slab5987_4096
Window.Hundred.safe5987
Window.Hundred.slab6863_0
Window.Hundred.slab6863_4096
Window.Hundred.safe6863
Window.Hundred.slab8761_0
Window.Hundred.slab8761_4096
Window.Hundred.slab8761_8192
Window.Hundred.safe8761
Window.Hundred.slab9491_0
Window.Hundred.slab9491_4096
Window.Hundred.slab9491_8192
Window.Hundred.safe9491
Window.Hundred.set12
Window.Hundred.paid12
Window.Hundred.hop12
Window.Hundred.slab317_0
Window.Hundred.safe317
Window.Hundred.slab1423_0
Window.Hundred.safe1423
Window.Hundred.slab2213_0
Window.Hundred.safe2213
Window.Hundred.slab2371_0
Window.Hundred.safe2371
Window.Hundred.slab2687_0
Window.Hundred.safe2687
Window.Hundred.slab3319_0
Window.Hundred.safe3319
Window.Hundred.slab3793_0
Window.Hundred.safe3793
Window.Hundred.slab4583_0
Window.Hundred.slab4583_4096
Window.Hundred.safe4583
Window.Hundred.slab6163_0
Window.Hundred.slab6163_4096
Window.Hundred.safe6163
Window.Hundred.slab6637_0
Window.Hundred.slab6637_4096
Window.Hundred.safe6637
Window.Hundred.slab8849_0
Window.Hundred.slab8849_4096
Window.Hundred.slab8849_8192
Window.Hundred.safe8849
Window.Hundred.slab10271_0
Window.Hundred.slab10271_4096
Window.Hundred.slab10271_8192
Window.Hundred.safe10271
Window.Hundred.set13
Window.Hundred.paid13
Window.Hundred.hop13
Window.Hundred.slab163_0
Window.Hundred.safe163
Window.Hundred.slab1783_0
Window.Hundred.safe1783
Window.Hundred.slab2593_0
Window.Hundred.safe2593
Window.Hundred.slab3079_0
Window.Hundred.safe3079
Window.Hundred.slab6481_0
Window.Hundred.slab6481_4096
Window.Hundred.safe6481
Window.Hundred.set14
Window.Hundred.paid14
Window.Hundred.hop14
Window.Hundred.slab167_0
Window.Hundred.safe167
Window.Hundred.slab997_0
Window.Hundred.safe997
Window.Hundred.slab1163_0
Window.Hundred.safe1163
Window.Hundred.slab1993_0
Window.Hundred.safe1993
Window.Hundred.slab2657_0
Window.Hundred.safe2657
Window.Hundred.slab4649_0
Window.Hundred.slab4649_4096
Window.Hundred.safe4649
Window.Hundred.slab5147_0
Window.Hundred.slab5147_4096
Window.Hundred.safe5147
Window.Hundred.slab9463_0
Window.Hundred.slab9463_4096
Window.Hundred.slab9463_8192
Window.Hundred.safe9463
Window.Hundred.slab9629_0
Window.Hundred.slab9629_4096
Window.Hundred.slab9629_8192
Window.Hundred.safe9629
Window.Hundred.slab10459_0
Window.Hundred.slab10459_4096
Window.Hundred.slab10459_8192
Window.Hundred.safe10459
Window.Hundred.slab10957_0
Window.Hundred.slab10957_4096
Window.Hundred.slab10957_8192
Window.Hundred.safe10957
Window.Hundred.slab11621_0
Window.Hundred.slab11621_4096
Window.Hundred.slab11621_8192
Window.Hundred.safe11621
Window.Hundred.set15
Window.Hundred.paid15
Window.Hundred.hop15
Window.Hundred.slab179_0
Window.Hundred.safe179
Window.Hundred.slab1069_0
Window.Hundred.safe1069
Window.Hundred.slab2137_0
Window.Hundred.safe2137
Window.Hundred.slab2671_0
Window.Hundred.safe2671
Window.Hundred.slab3917_0
Window.Hundred.safe3917
Window.Hundred.slab4273_0
Window.Hundred.slab4273_4096
Window.Hundred.safe4273
Window.Hundred.slab4451_0
Window.Hundred.slab4451_4096
Window.Hundred.safe4451
Window.Hundred.slab5519_0
Window.Hundred.slab5519_4096
Window.Hundred.safe5519
Window.Hundred.slab6053_0
Window.Hundred.slab6053_4096
Window.Hundred.safe6053
Window.Hundred.slab7121_0
Window.Hundred.slab7121_4096
Window.Hundred.safe7121
Window.Hundred.slab7477_0
Window.Hundred.slab7477_4096
Window.Hundred.safe7477
Window.Hundred.slab9257_0
Window.Hundred.slab9257_4096
Window.Hundred.slab9257_8192
Window.Hundred.safe9257
Window.Hundred.set16
Window.Hundred.paid16
Window.Hundred.hop16
Window.Hundred.slab389_0
Window.Hundred.safe389
Window.Hundred.slab971_0
Window.Hundred.safe971
Window.Hundred.slab1747_0
Window.Hundred.safe1747
Window.Hundred.slab3299_0
Window.Hundred.safe3299
Window.Hundred.slab3881_0
Window.Hundred.safe3881
Window.Hundred.slab4463_0
Window.Hundred.slab4463_4096
Window.Hundred.safe4463
Window.Hundred.slab4657_0
Window.Hundred.slab4657_4096
Window.Hundred.safe4657
Window.Hundred.slab5821_0
Window.Hundred.slab5821_4096
Window.Hundred.safe5821
Window.Hundred.slab10477_0
Window.Hundred.slab10477_4096
Window.Hundred.slab10477_8192
Window.Hundred.safe10477
Window.Hundred.slab11059_0
Window.Hundred.slab11059_4096
Window.Hundred.slab11059_8192
Window.Hundred.safe11059
Window.Hundred.slab11447_0
Window.Hundred.slab11447_4096
Window.Hundred.slab11447_8192
Window.Hundred.safe11447
Window.Hundred.slab12611_0
Window.Hundred.slab12611_4096
Window.Hundred.slab12611_8192
Window.Hundred.slab12611_12288
Window.Hundred.safe12611
Window.Hundred.set17
Window.Hundred.paid17
Window.Hundred.hop17
Window.Hundred.reach1
Window.Hundred.reach2
Window.Hundred.reach3
Window.Hundred.reach4
Window.Hundred.reach5
Window.Hundred.reach6
Window.Hundred.reach7
Window.Hundred.reach8
Window.Hundred.reach9
Window.Hundred.reach10
Window.Hundred.reach11
Window.Hundred.reach12
Window.Hundred.reach13
Window.Hundred.reach14
Window.Hundred.reach15
Window.Hundred.reach16
Window.Hundred.reach17
Window.Hundred.is_lcm
Window.Hundred.proved
Window.Hundred.at_hundred
Window.Hundred.count_labels
Window.Hundred.exact_labels
Window.Hundred.label_for_width
Window.Hundred.later_width
Window.Hundred.digits
Window.Hundred.packed_bytes
Window.Hundred.through
Window.Hundred.small_reader
Window.Hundred.required
Window.Hundred.next_too_big
Window.Hundred.missing
Window.Hundred.clash
Window.Hundred.lost_at_most_one
Window.Hundred.left_over
Window.Hundred.force_index
Window.Hundred.family_bound
Window.Hundred.piece
Window.Hundred.priced_iff
Window.Hundred.quotient
Window.Hundred.unavoidable
Window.Hundred.twenty_five
Window.Hundred.must_keep
Window.Hundred.exact_one_missing
Window.Hundred.seen_baseline
Window.Hundred.at_seventeen
Window.Hundred.complete_band
Window.Hundred.no_prime
Window.Hundred.prices
Window.Hundred.distinct_answers
Window.Hundred.enough_fixed
Window.Hundred.tiny_labels
Window.Hundred.only_test
Window.Hundred.neighbours
Window.Hundred.compulsory
Window.Hundred.fixed_price
Window.Hundred.gcd_price
Window.Hundred.same_path
Window.Hundred.path_bound
Window.Hundred.forced_route
Window.Hundred.table
Window.Hundred.adaptive
Window.Hundred.adaptive_price
Window.Hundred.read_one
Window.Hundred.admits
Window.Hundred.transport
Window.Hundred.still_eleven
Window.Hundred.same_route
Window.Hundred.still_six
Window.Hundred.prices_at_infinity
Window.Hundred.in_screen
Window.Hundred.next_screen
Window.Hundred.all_periodic
Window.Hundred.shrink
Window.Hundred.cap1
Window.Hundred.cap2
Window.Hundred.cap3
Window.Hundred.cap4
Window.Hundred.cap5
Window.Hundred.cap6
Window.Hundred.cap7
Window.Hundred.cap8
Window.Hundred.cap9
Window.Hundred.cap10
Window.Hundred.cap11
Window.Hundred.cap12
Window.Hundred.cap13
Window.Hundred.cap14
Window.Hundred.cap15
Window.Hundred.cap16
Window.Hundred.cap17
Window.Hundred.survivors
Window.Hundred.new_five
Window.Hundred.joint_period
Window.Hundred.roster
Window.Hundred.single_witnesses
Window.Hundred.core_screen
Window.Hundred.every_single
Window.Hundred.one_needed
Window.Hundred.sufficient_iff
Window.Hundred.minimum_panels
Window.Hundred.five_left
Window.Hundred.still_exact""".split()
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
 "ReaderResult": "claim-window-exponents/ReaderResult.lean"
}
MODULES=list(PRIOR)+"Packed ScanBlock Bridge Hop01 Hop02 Hop03 Hop04 Hop05 Hop06 Hop07 Hop08 Hop09 Hop10 Hop11 Hop12 Hop13 Hop14 Hop15 Hop16 Hop17 AtHundred LostPrime CofactorCost ElevenQuestions SixQuestions FarAway HundredAudit CarryMore FiveMore SingleFailures LeastTables FinalAudit".split()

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
    with tempfile.TemporaryDirectory(prefix="hundred-") as tmp:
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
            if m in ("HundredAudit","FinalAudit"):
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
        proof=d/"hundred.ndjson"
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
