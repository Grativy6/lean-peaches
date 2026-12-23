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
NAMES="""Window.OddSurvey.reports_monic
Window.OddSurvey.reports_at
Window.OddSurvey.eval_eq
Window.OddSurvey.eval_ne
Window.OddSurvey.too_many
Window.OddSurvey.common_price
Window.OddSurvey.mismatch
Window.OddSurvey.extra_cost
Window.OddSurvey.covered_by
Window.OddSurvey.pay_distance
Window.OddSurvey.pay_price
Window.OddSurvey.Pack.read
Window.OddSurvey.scaled_value
Window.OddSurvey.Pack.cover
Window.OddSurvey.Pack.short
Window.OddSurvey.Pack.only
Window.OddSurvey.only_13
Window.OddSurvey.only_15
Window.OddSurvey.only_17
Window.OddSurvey.only_19
Window.OddSurvey.only_21
Window.OddSurvey.only_23
Window.OddSurvey.only_25
Window.OddSurvey.only_31
Window.OddSurvey.only_33
Window.OddSurvey.only_35
Window.OddSurvey.only_37
Window.OddSurvey.only_39
Window.OddSurvey.only_41
Window.OddSurvey.only_43
Window.OddSurvey.only_45
Window.OddSurvey.only_47
Window.OddSurvey.only_49
Window.OddSurvey.only_51
Window.OddSurvey.only_53
Window.OddSurvey.only_55
Window.OddSurvey.only_57
Window.OddSurvey.only_59
Window.OddSurvey.only_61
Window.OddSurvey.only_63
Window.OddSurvey.only_65
Window.OddSurvey.only_67
Window.OddSurvey.only_69
Window.OddSurvey.only_71
Window.OddSurvey.only_73
Window.OddSurvey.only_75
Window.OddSurvey.only_77
Window.OddSurvey.only_79
Window.OddSurvey.only_81
Window.OddSurvey.only_83
Window.OddSurvey.only_85
Window.OddSurvey.only_87
Window.OddSurvey.only_89
Window.OddSurvey.only_93
Window.OddSurvey.only_95
Window.OddSurvey.only_97
Window.OddSurvey.only_99
Window.OddSurvey.only_101
Window.OddSurvey.only_103
Window.OddSurvey.only_105
Window.OddSurvey.only_107
Window.OddSurvey.only_109
Window.OddSurvey.only_111
Window.OddSurvey.only_113
Window.OddSurvey.only_115
Window.OddSurvey.only_117
Window.OddSurvey.only_119
Window.OddSurvey.only_121
Window.OddSurvey.only_125
Window.OddSurvey.only_127
Window.OddSurvey.only_129
Window.OddSurvey.only_131
Window.OddSurvey.only_133
Window.OddSurvey.only_135
Window.OddSurvey.divide_nodes
Window.OddSurvey.error_split
Window.OddSurvey.residual_mode
Window.OddSurvey.away_roots
Window.OddSurvey.term_close
Window.OddSurvey.if_far
Window.OddSurvey.two_degree
Window.OddSurvey.probe_three
Window.OddSurvey.offset_eval
Window.OddSurvey.reading_ok
Window.OddSurvey.square_control
Window.OddSurvey.PairPack.read
Window.OddSurvey.PairPack.cover
Window.OddSurvey.PairPack.only
Window.OddSurvey.no_square_91
Window.OddSurvey.only_91
Window.OddSurvey.no_square_123
Window.OddSurvey.only_123
Window.OddSurvey.checked
Window.OddSurvey.isolated
Window.OddSurvey.factorial_bits
Window.OddSurvey.price_tight
Window.OddSurvey.small_lcm
Window.OddSurvey.narrow_hit
Window.OddSurvey.early_low
Window.OddSurvey.one_hundred_thirty_seven
Window.Many.signed_next
Window.Many.before_edge
Window.Many.run_chunk
Window.Many.through_blocks
Window.Many.unit_chunk
Window.Many.unit_skip
Window.Many.twice_width
Window.Many.signed_even
Window.Many.sheet_count
Window.Many.sheet_piece
Window.Many.full_patch
Window.Many.sheet_past
Window.Many.read_blocks
Window.Many.patch_step
Window.Many.small_response
Window.Many.patch_sum
Window.Many.normal_tail
Window.Many.height_sum
Window.Many.height_four
Window.Many.whole_high
Window.Many.whole_shift
Window.Many.swallowed
Window.Many.shift_up
Window.Many.shift_choose
Window.Many.shift_signed
Window.Many.past_high
Window.Many.past_error
Window.Many.root_fact
Window.Many.bill_pos
Window.Many.negative_one
Window.Many.lane_factor
Window.Many.entry_one
Window.Many.exit_one
Window.Many.balance.mul
Window.Many.balance.choose
Window.Many.balance.smooth
Window.Many.balance.constant
Window.Many.signed_fact
Window.Many.slope_unit
Window.Many.slope_balance
Window.Many.linear_here
Window.Many.Regular.pos
Window.Many.Regular.blocks
Window.Many.total_shift
Window.Many.raw_shift
Window.Many.charges
Window.Many.resolution
Window.Many.exact_at
Window.Many.shallow_value
Window.Many.outside_factor
Window.Many.outside_price
Window.Many.outside_bill
Window.Many.other_value
Window.Many.Band.near
Window.Many.tag_lt
Window.Many.tag_lane
Window.Many.tag_odd
Window.Many.Regular.large
Window.Many.Regular.allowance_odd
Window.Many.Regular.time
Window.Many.possible_of_hit
Window.Many.Possible.inside
Window.Many.Possible.short
Window.Many.Possible.small
Window.Many.same_tag
Window.Many.possible_count
Window.Many.span_eq
Window.Many.safe_band
Window.Many.hit_count
Window.Many.rows_count
Window.Many.same_low
Window.Many.low_shift
Window.Many.rising_one
Window.Many.unit_digit
Window.Many.term_digit
Window.Many.up_digit
Window.Many.stable_choose
Window.Many.stable_signed
Window.Many.LaneAt.odd
Window.Many.Edge.deep
Window.Many.mixed_product
Window.Many.Edge.prior
Window.Many.uniform_past
Window.Many.common_rate
Window.Many.exact_gap
Window.Many.normalized_digit
Window.Many.pay_digit
Window.Many.bill_divides
Window.Many.Edge.bill_bound
Window.Many.test_pair
Window.Many.one_pair
Window.Many.all_or_none
Window.Many.band_always
Window.Many.scale_bound
Window.Many.scaled
Window.Many.guaranteed
Window.Many.expected_137
Window.Many.small
Window.Many.seventeen
Window.Many.delayed137
Window.Many.sharp_sixteen
Window.OddSurvey.only_11
Window.OddSurvey.only_27
Window.OddSurvey.only_29
Window.OddSurvey.odd_high
Window.OddSurvey.odd_through_137""".split()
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
 "ParityLaw": "claim-window-critical-odd/ParityLaw.lean",
 "WiderMeter": "claim-window-high-divisors/WiderMeter.lean",
 "CrossProduct": "claim-window-high-divisors/CrossProduct.lean",
 "Chunk": "claim-window-high-divisors/Chunk.lean",
 "InsideSlope": "claim-window-high-divisors/InsideSlope.lean",
 "Resolution": "claim-window-high-divisors/Resolution.lean",
 "QuarterBase": "claim-window-high-divisors/QuarterBase.lean",
 "QuarterWave": "claim-window-high-divisors/QuarterWave.lean",
 "Boundary": "claim-window-high-divisors/Boundary.lean",
 "BoundaryBit": "claim-window-high-divisors/BoundaryBit.lean",
 "RoomBound": "claim-window-high-divisors/RoomBound.lean",
 "ElevenControl": "claim-window-high-divisors/ElevenControl.lean",
 "AllBlocks": "claim-window-high-divisors/AllBlocks.lean",
 "HighRow": "claim-window-high-divisors/HighRow.lean",
 "LiftingCell": "claim-window-high-divisors/LiftingCell.lean",
 "ChooseBit": "claim-window-high-divisors/ChooseBit.lean",
 "FirstExit": "claim-window-high-divisors/FirstExit.lean",
 "OneChoice": "claim-window-high-divisors/OneChoice.lean",
 "ExitWitness": "claim-window-high-divisors/ExitWitness.lean",
 "CompactCount": "claim-window-high-divisors/CompactCount.lean",
 "Pulse": "claim-window-sixteen/Pulse.lean",
 "Column": "claim-window-sixteen/Column.lean",
 "Period": "claim-window-sixteen/Period.lean",
 "Inverse": "claim-window-sixteen/Inverse.lean",
 "Resume": "claim-window-sixteen/Resume.lean",
 "Handoff": "claim-window-sixteen/Handoff.lean",
 "Gap": "claim-window-sixteen/Gap.lean",
 "PascalError": "claim-window-two-readings/PascalError.lean",
 "Curvature": "claim-window-two-readings/Curvature.lean",
 "TwoReadings": "claim-window-two-readings/TwoReadings.lean",
 "LinearClass": "claim-window-two-readings/LinearClass.lean",
 "Route": "claim-window-two-readings/Route.lean",
 "Scan": "claim-window-two-readings/Scan.lean",
 "FindAll": "claim-window-two-readings/FindAll.lean"
}
MODULES=list(PRIOR)+"MonicSamples Crowding DeepList Batch13 Batch31 Batch65 Batch83 Batch101 Batch119 MissingTwo PairCover ProbeThree PairDecision TwoPairs All137 Blocks Sheet LastPiece PriorPiece BinomialShift CutAt LocalRate RootComparison OtherResidues SafeRange RowsPerBlock FirstOrder CommonSlope LeadingBit SharpCut Through137 ManyAudit".split()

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
    with tempfile.TemporaryDirectory(prefix="many-block-") as tmp:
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
            if m=="ManyAudit":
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
        proof=d/"many-block.ndjson"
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
