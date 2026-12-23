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
NAMES="""Window.High.wider_mul
Window.High.wide_choose
Window.High.wide_even
Window.High.wide_count
Window.High.row_next
Window.High.open_count
Window.High.level_zero
Window.High.one_anchor
Window.High.normal_part
Window.High.crossing
Window.High.product_track
Window.High.passed
Window.High.add_block
Window.High.ordinary_piece
Window.High.odd_tail
Window.High.even_pair
Window.High.first_piece
Window.High.regular
Window.High.from_two
Window.High.cast_same
Window.High.resolution
Window.High.exact_bit
Window.High.regular_iff
Window.High.start_four
Window.High.smooth_start
Window.High.two_places
Window.High.first_values
Window.High.phase_even
Window.High.wave_unit
Window.High.coeff_at_odd
Window.High.quarter_math
Window.High.quarter_piece
Window.High.toll_cast
Window.High.mark_cases
Window.High.quarter_shape
Window.High.quarter_one
Window.High.quarter_more
Window.High.half_step
Window.High.quarter_at_four
Window.High.quarter_at_three
Window.High.quarter_extra
Window.High.boundary_bit
Window.High.parity_checks
Window.High.rebate_lower
Window.High.eight_price
Window.High.room_bound
Window.High.eligible
Window.High.within
Window.High.unique_when
Window.High.eleven_size
Window.High.eleven_scan
Window.High.eleven_exact
Window.High.eleven_wrong
Window.High.eleven_strict
Window.High.split_block
Window.High.full_response
Window.High.quarter_half
Window.High.compare_full
Window.High.quarter_restriction
Window.High.Later.ends
Window.High.Later.one
Window.High.later_unique
Window.High.layout
Window.High.unpack
Window.High.test_unique
Window.High.high_divides
Window.High.high_hit
Window.High.high_unique
Window.High.Later.cell
Window.High.origin
Window.High.Lane.change
Window.High.u_room
Window.High.Lane.prices
Window.High.Lane.next_cell
Window.High.Lane.bits
Window.High.first_new
Window.High.Lane.cost_total
Window.High.Lane.precision
Window.High.odd_cancel
Window.High.Lane.track
Window.High.same_miss
Window.High.Lane.fork
Window.High.reads_iff
Window.High.Lane.valid
Window.High.Lane.congruence
Window.High.Lane.low
Window.High.Lane.minimum
Window.High.weaker
Window.High.Lane.keeps
Window.High.Lane.rising
Window.High.Lane.fits_iff
Window.High.Lane.first_iff
Window.High.Lane.fast
Window.High.Later.survives
Window.High.Later.stays
Window.High.Later.forced
Window.High.Lane.later_iff
Window.High.identify
Window.High.normal_lane
Window.High.reject_eleven
Window.High.repack
Window.High.UpperTest.only
Window.High.test_equivalence
Window.High.selected_depth
Window.High.check_one
Window.High.StopProof.first
Window.High.StopProof.drops
Window.High.seal_with
Window.High.lower_after
Window.High.half_lcm
Window.High.strip
Window.High.inner
Window.High.two_routes
Window.High.at_most_two
Window.High.one_before
Window.High.choose_eq
Window.High.compact_spec
Window.High.clears_iff
Window.High.receipt_iff
Window.High.checked_one
Window.High.checked_batch
Window.High.GoodRange.join
Window.High.at_seventeen
Window.High.at_twenty_three
Window.High.segment_9
Window.High.segment_41
Window.High.segment_73
Window.High.segment_105
Window.High.segment_137
Window.High.segment_169
Window.High.segment_201
Window.High.segment_233
Window.High.checked_9
Window.High.segment_257
Window.High.segment_289
Window.High.segment_321
Window.High.segment_353
Window.High.segment_385
Window.High.segment_417
Window.High.segment_449
Window.High.segment_481
Window.High.checked_257
Window.High.segment_513
Window.High.segment_545
Window.High.segment_577
Window.High.segment_609
Window.High.segment_641
Window.High.segment_673
Window.High.segment_705
Window.High.segment_737
Window.High.checked_513
Window.High.segment_769
Window.High.segment_801
Window.High.segment_833
Window.High.segment_865
Window.High.segment_897
Window.High.segment_929
Window.High.segment_961
Window.High.segment_993
Window.High.checked_769
Window.High.covered
Window.High.drop_top
Window.High.cut_iff
Window.High.first_outside""".split()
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
 "BlockRing": "claim-window-odd-blocks/BlockRing.lean",
 "HarmonicPair": "claim-window-odd-blocks/HarmonicPair.lean",
 "Harmonic": "claim-window-odd-blocks/Harmonic.lean",
 "BlockProduct": "claim-window-odd-blocks/BlockProduct.lean",
 "Perturb": "claim-window-odd-blocks/Perturb.lean",
 "Meter": "claim-window-odd-blocks/Meter.lean",
 "Depth": "claim-window-odd-blocks/Depth.lean",
 "OldNumerator": "claim-window-odd-blocks/OldNumerator.lean",
 "Tighter": "claim-window-odd-blocks/Tighter.lean",
 "Savings": "claim-window-odd-blocks/Savings.lean",
 "FourTimes": "claim-window-odd-blocks/FourTimes.lean",
 "LcmBand": "claim-window-odd-blocks/LcmBand.lean",
 "OddFrontier": "claim-window-odd-blocks/OddFrontier.lean",
 "ProductResponse": "claim-window-critical-odd/ProductResponse.lean",
 "ResponseTools": "claim-window-critical-odd/ResponseTools.lean",
 "BlockResponse": "claim-window-critical-odd/BlockResponse.lean",
 "Calibrate": "claim-window-critical-odd/Calibrate.lean",
 "ShortLCM": "claim-window-critical-odd/ShortLCM.lean",
 "SeparationOdd": "claim-window-critical-odd/SeparationOdd.lean",
 "HalfSector": "claim-window-critical-odd/HalfSector.lean",
 "OddDistance": "claim-window-critical-odd/OddDistance.lean",
 "LongLCM": "claim-window-critical-odd/LongLCM.lean",
 "Complement": "claim-window-critical-odd/Complement.lean",
 "OutsideLCM": "claim-window-critical-odd/OutsideLCM.lean",
 "SmallMultipliers": "claim-window-critical-odd/SmallMultipliers.lean",
 "BalancedOdd": "claim-window-critical-odd/BalancedOdd.lean",
 "OneRival": "claim-window-critical-odd/OneRival.lean",
 "OutsideTable": "claim-window-critical-odd/OutsideTable.lean",
 "Block17": "claim-window-critical-odd/Block17.lean",
 "LaterOdd": "claim-window-critical-odd/LaterOdd.lean",
 "ScalePay": "claim-window-critical-odd/ScalePay.lean",
 "FiveSaved": "claim-window-critical-odd/FiveSaved.lean",
 "ParityLaw": "claim-window-critical-odd/ParityLaw.lean"
}
MODULES=list(PRIOR)+"WiderMeter CrossProduct Chunk InsideSlope Resolution QuarterBase QuarterWave Boundary BoundaryBit RoomBound ElevenControl AllBlocks HighRow LiftingCell ChooseBit FirstExit OneChoice ExitWitness TwoRoutes CompactCount RecordBatch Rows9 Rows257 Rows513 Rows769 FirstBand HighAudit".split()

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
    modules,names,pinfile=MODULES,NAMES,"pins.json"
    files=json.loads((ROOT/pinfile).read_bytes())
    need(files==pins(modules),"Changed source bytes")
    print("Matched",len(files),"source files",flush=True)
    with tempfile.TemporaryDirectory(prefix="upper-band-") as tmp:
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
            if m=="HighAudit":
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
        proof=d/"upper-band.ndjson"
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
