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
NAMES="""Window.Turn.first_falling
Window.Turn.first_term
Window.Turn.falling_end
Window.Turn.terms_end
Window.Turn.add_column
Window.Turn.slide
Window.Turn.falling_step
Window.Turn.term_step
Window.Turn.norm_step
Window.Turn.norm_pos
Window.Turn.scaled
Window.Turn.at_falling
Window.Turn.at_terms
Window.Turn.at_center
Window.Turn.at_hit
Window.Turn.exact_hit
Window.Turn.linear_factor
Window.Turn.second_factor
Window.Turn.third_factor
Window.Turn.linear_term
Window.Turn.second_term
Window.Turn.third_term
Window.Turn.head
Window.Turn.absent
Window.Turn.turn
Window.Turn.next
Window.Turn.positive_second
Window.Turn.negative_second
Window.Turn.unique
Window.Turn.twenty_three
Window.Turn.first_nonzero
Window.Turn.pitch_pos
Window.Turn.block_pos
Window.Turn.scale_strict
Window.Turn.block_more
Window.Turn.room
Window.Turn.bounded
Window.Turn.coefficient
Window.Turn.collect
Window.Turn.each
Window.Turn.tail
Window.Turn.scale_le
Window.Turn.head_le
Window.Turn.small
Window.Turn.order_bounds
Window.Turn.high
Window.Turn.estimate
Window.Turn.close
Window.Turn.power_step
Window.Turn.nearest
Window.Turn.pay_power
Window.Turn.no_doubling
Window.Turn.relative
Window.Turn.units
Window.Turn.separation
Window.Turn.scaled_equal
Window.Turn.exponent_grows
Window.Turn.factor
Window.Turn.far_center
Window.Turn.two_powers
Window.Turn.actual_pair
Window.Turn.cubic_pair
Window.Turn.prefix_monotone
Window.Turn.above
Window.Turn.sum_value
Window.Turn.const_value
Window.Turn.minus_value
Window.Turn.times_value
Window.Turn.power_value
Window.Turn.lift_value
Window.Turn.reversed_value
Window.Turn.original_value
Window.Turn.edge_value
Window.Turn.checked
Window.Turn.line_value
Window.Turn.ticket16
Window.Turn.ticket23
Window.Turn.ticket8
Window.Turn.ticket4
Window.Turn.ticket2
Window.Turn.from16
Window.Turn.from23
Window.Turn.from8
Window.Turn.from4
Window.Turn.from2
Window.Turn.first_row
Window.Turn.previous
Window.Turn.sharp16
Window.Turn.sharp23
Window.Turn.sharp8
Window.Turn.sharp4
Window.Turn.sharp2
Window.Turn.compare
Window.Turn.positive_gap
Window.Turn.evaluate_product
Window.Turn.second_expansion
Window.Turn.fourth_expansion
Window.Turn.eighth_expansion
Window.Turn.odd_second
Window.Turn.odd_fourth
Window.Turn.odd_eighth
Window.Turn.grid2
Window.Turn.grid4
Window.Turn.grid8
Window.Turn.exact_grid
Window.Turn.full_grids
Window.Turn.on_shift
Window.Turn.bound_positive
Window.Turn.bound_negative
Window.Turn.ratio_scale
Window.Turn.two
Window.Turn.beyond
Window.Turn.line16
Window.Turn.line23
Window.Turn.eight
Window.Turn.four
Window.Turn.parity
Window.Turn.lower_scale
Window.Turn.parity_scale
Window.Turn.four_scale
Window.Turn.eight_scale
Window.Turn.sixteen_scale
Window.Turn.limit_of_scale
Window.Turn.all_four
Window.Turn.power_window
Window.Turn.lower_power
Window.Turn.upper_power
Window.Turn.parsed
Window.Turn.length_gap
Window.Turn.room_iff
Window.Turn.equal_tag
Window.Turn.window_bound
Window.Turn.parity_window
Window.Turn.lengths
Window.Turn.large_windows
Window.Turn.close_8192
Window.Turn.ones_iff
Window.Turn.low_bits
Window.Turn.marked
Window.Turn.root_divide
Window.Turn.drop_bits
Window.Turn.two_streams
Window.Turn.predecessor
Window.Turn.square_root_signal
Window.Turn.input_beyond
Window.Turn.fixed_room
Window.Turn.low_ones
Window.Turn.exponent_limit
Window.Turn.single_stream
Window.Turn.excludes
Window.Turn.root_eq
Window.Turn.word_iff
Window.Turn.combine
Window.Turn.stream0
Window.Turn.stream1
Window.Turn.depth_paid
Window.Turn.two_words
Window.Turn.complete
Window.Turn.length_if
Window.Turn.all_later
Window.Turn.revised_window
Window.Turn.absolute_gaps
Window.Turn.choose_ordinary
Window.Turn.ordinary_count
Window.Turn.classify_length
Window.Turn.all_counts
Window.Turn.exact_warning
Window.Turn.original_exceptions
Window.Turn.pure_value
Window.Turn.through23
Window.Turn.positive_all
Window.Turn.falls
Window.Turn.before
Window.Turn.crossing
Window.Turn.first_flip
Window.Turn.middle_quarters
Window.Turn.runway
Window.Turn.last_two
Window.Turn.odd_tail
Window.Turn.quarters
Window.Turn.next_zero
Window.Turn.read_off
Window.Turn.pattern
Window.Turn.giant_block
Window.Turn.blocks_iff
Window.Turn.single
Window.Turn.widths
Window.Turn.only_even
Window.Turn.only_odd
Window.Turn.even_record
Window.Turn.odd_record""".split()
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
    "LiftBound": "claim-window-sixteen/LiftBound.lean",
    "Table16": "claim-window-sixteen/Table16.lean",
    "Reach16": "claim-window-sixteen/Reach16.lean"
}
MODULES=list(PRIOR)+"CenterShift ToCount FirstTerms TurnAt CoefficientBound TailControl Direction NoDoubling Spacing Residues Horner Bands VerifiedBands ThresholdsHere RootGap Grid Divisor PayGap FourScales ExponentSpace BinaryLength TaggedWindows BitWindows SquareSignal TwoStreamsHere EvenScreen OddScreen BeyondMillion TurnResults TurnAudit FirstTurn LastDigitsHere TheRun RunRecord RecordPositions FullTurnAudit".split()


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
    files=json.loads((ROOT/"full-pins.json").read_bytes())
    need(files==pins(),"Changed source bytes")
    previous=json.loads((ROOT/"pins.json").read_bytes())
    need(all(files[m]==v for m,v in previous.items()),"Changed first pass")
    print("Matched",len(files),"source files",flush=True)
    with tempfile.TemporaryDirectory(prefix="turn-") as tmp:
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
            if m=="FullTurnAudit":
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
        proof=d/"turn.ndjson"
        with proof.open("xb") as out:
            subprocess.run(["leanexport","FullTurnAudit","--",*NAMES],env=env,cwd=d,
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
    previous=ROOT/"full-replay.json"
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
