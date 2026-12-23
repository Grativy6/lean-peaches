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
NAMES="""Window.Amp.top_eq
Window.Amp.bump
Window.Amp.outer
Window.Amp.weighted
Window.Amp.true_near
Window.Amp.less_twice
Window.Amp.located
Window.Amp.mass_right
Window.Amp.mass_step
Window.Amp.common_mass
Window.Amp.pair_product
Window.Amp.reach_step
Window.Amp.around
Window.Amp.grow_twice
Window.Amp.lcm_room
Window.Amp.sufficient_mass
Window.Amp.at_zero
Window.Amp.first
Window.Amp.add_last
Window.Amp.backwards
Window.Amp.minus_one
Window.Amp.base_step
Window.Amp.origin
Window.Amp.from_left
Window.Amp.from_right
Window.Amp.covers
Window.Amp.positive_anchor
Window.Amp.negative_anchor
Window.Amp.ref_zero
Window.Amp.honest
Window.Amp.match_anchor
Window.Amp.every_factor
Window.Amp.separation
Window.Amp.near_distance
Window.Amp.near_short
Window.Amp.large_enough
Window.Amp.decode
Window.Amp.one_more_run
Window.Amp.price_range
Window.Amp.price_fixed
Window.Amp.target_right
Window.Amp.outside_iff
Window.Amp.accepted_iff
Window.Amp.binomial
Window.Amp.width_rule
Window.Amp.width_pos
Window.Amp.smaller
Window.Amp.width_lt
Window.Amp.no_extension
Window.Amp.across_rule
Window.Amp.across_pos
Window.Amp.spacing_spec
Window.Amp.spacing_pos
Window.Amp.same_spacing
Window.Amp.match_transfer
Window.Amp.same_iff
Window.Amp.exact_record
Window.Amp.recover
Window.Amp.capacity
Window.Amp.least_states
Window.Amp.bits
Window.Amp.fixed_iff
Window.Amp.pay
Window.Amp.always
Window.Amp.late
Window.Amp.short_decode
Window.Amp.shortest
Window.Amp.enough_by
Window.Amp.useful
Window.Amp.distinct_parts
Window.Amp.all_parts
Window.Amp.spacing_rule
Window.Amp.independent
Window.Amp.formed
Window.Amp.exact_ratio
Window.Amp.rhythm
Window.Amp.growth
Window.Amp.enough_at_three
Window.Amp.reference
Window.Amp.density
Window.Amp.no_rounding
Window.Amp.scaled
Window.Amp.exact_price
Window.Amp.fixed_price
Window.Amp.pattern_quotient
Window.Amp.ratio_pos
Window.Amp.arithmetic_price
Window.Amp.includes
Window.Amp.full_mass
Window.Amp.sub_mass
Window.Amp.endpoint
Window.Amp.column_ratio
Window.Amp.unit_iff
Window.Amp.first_column
Window.Amp.rare
Window.Amp.all_small
Window.Amp.product_bridge
Window.Amp.shared
Window.Amp.append_one
Window.Amp.unscale
Window.Amp.price_step
Window.Amp.load_mono
Window.Amp.price_test
Window.Amp.automatic
Window.Amp.end_test
Window.Amp.later_sixteen
Window.Amp.later_seventeen
Window.Amp.lower_corners
Window.Amp.sixteen_last
Window.Amp.seventeen_last
Window.Amp.read_iff
Window.Amp.check_iff
Window.Amp.unique_iff
Window.Amp.possible
Window.Amp.previous
Window.Amp.later_unique
Window.Amp.start_limits
Window.Amp.first_rank
Window.Amp.ranks
Window.Amp.rank_injective
Window.Amp.actual_states
Window.Amp.options_close
Window.Amp.consistent_at_hit
Window.Amp.past_hit
Window.Amp.controls_valid
Window.Amp.exactly_these
Window.Amp.twenty_seven
Window.Amp.every_pair
Window.Amp.agreed
Window.Amp.too_large
Window.Amp.estimate
Window.Amp.real_late
Window.Amp.along_count
Window.Amp.fare
Window.Amp.twice_passes
Window.Amp.exactly_two
Window.Amp.exactly_one
Window.Amp.sixteen_square
Window.Amp.seventeen_square
Window.Amp.sixteen_last_count
Window.Amp.seventeen_last_count
Window.Amp.old_friends
Window.Amp.one_bit_between
Window.Amp.two_controls
Window.Amp.accumulated
Window.Amp.gain_positive
Window.Amp.equivalent
Window.Amp.unit_pos
Window.Amp.price_law
Window.Amp.exact_quote
Window.Amp.surplus
Window.Amp.needed_eq
Window.Amp.correct
Window.Amp.ordinary
Window.Amp.remainder_row
Window.Amp.between
Window.Amp.rank_rule
Window.Amp.single
Window.Amp.locate_ok
Window.Amp.one_side
Window.Amp.unique_row
Window.Amp.bounds
Window.Amp.within
Window.Amp.encoded
Window.Amp.trial_iff
Window.Amp.enumerate
Window.Amp.all_odd
Window.Amp.price
Window.Amp.monotone_price
Window.Amp.costs
Window.Amp.threshold16
Window.Amp.threshold17
Window.Amp.beyond_sixteen
Window.Amp.control_pair
Window.Amp.backward
Window.Amp.tiny_list
Window.Amp.ambiguous_iff
Window.Amp.probe_iff
Window.Amp.clearHere_iff
Window.Amp.hard_exact
Window.Amp.hard_order
Window.Amp.hard_parts
Window.Amp.exception_parts
Window.Amp.part16_49
Window.Amp.part16_817
Window.Amp.part16_1585
Window.Amp.part16_2353
Window.Amp.part16_3121
Window.Amp.table16
Window.Amp.part17_52
Window.Amp.part17_820
Window.Amp.part17_1588
Window.Amp.part17_2356
Window.Amp.part17_3124
Window.Amp.part17_3892
Window.Amp.part17_4660
Window.Amp.part17_5428
Window.Amp.part17_6196
Window.Amp.part17_6964
Window.Amp.part17_7732
Window.Amp.part17_8500
Window.Amp.part17_9268
Window.Amp.part17_10036
Window.Amp.part17_10804
Window.Amp.part17_11572
Window.Amp.part17_12340
Window.Amp.part17_13108
Window.Amp.part17_13876
Window.Amp.table17
Window.Amp.count_all
Window.Amp.exact_split
Window.Amp.all_sixteen
Window.Amp.only_one
Window.Amp.truthful
Window.Amp.eighty_three""".split()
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
    "PascalError": "claim-window-two-readings/PascalError.lean",
    "Curvature": "claim-window-two-readings/Curvature.lean",
    "TwoReadings": "claim-window-two-readings/TwoReadings.lean",
    "LinearClass": "claim-window-two-readings/LinearClass.lean",
    "Route": "claim-window-two-readings/Route.lean",
    "Stable": "claim-window-two-readings/Stable.lean",
    "BlockRing": "claim-window-odd-blocks/BlockRing.lean",
    "HarmonicPair": "claim-window-odd-blocks/HarmonicPair.lean",
    "Harmonic": "claim-window-odd-blocks/Harmonic.lean",
    "BlockProduct": "claim-window-odd-blocks/BlockProduct.lean",
    "Perturb": "claim-window-odd-blocks/Perturb.lean",
    "Meter": "claim-window-odd-blocks/Meter.lean",
    "Depth": "claim-window-odd-blocks/Depth.lean",
    "FullBranch": "claim-window-two-readings/FullBranch.lean",
    "Continue": "claim-window-two-readings/Continue.lean",
    "Branches": "claim-window-binary/Branches.lean",
    "Binomial": "claim-window-binary/Binomial.lean",
    "LiftBound": "claim-window-sixteen/LiftBound.lean",
    "Advance": "claim-window-sixteen/Advance.lean",
    "AnyLimit": "claim-window-binary/AnyLimit.lean",
    "AnyJump": "claim-window-binary/AnyJump.lean",
    "Interpolation": "claim-window-cover/Interpolation.lean",
    "Endings": "claim-window-cover/Endings.lean",
    "CoverBound": "claim-window-cover/CoverBound.lean",
    "Slice": "claim-window-cover/Slice.lean",
    "FullDepth": "claim-window-cover/FullDepth.lean",
    "DeepCount": "claim-window-cover/DeepCount.lean",
    "ZeroPlaces": "claim-window-cover/ZeroPlaces.lean",
    "Prices": "claim-window-cover/Prices.lean",
    "Census": "claim-window-stable/Census.lean",
    "Permanent": "claim-window-stable/Permanent.lean",
    "Plateau": "claim-window-stable/Plateau.lean",
    "AtLength": "claim-window-stable/AtLength.lean",
    "Price": "claim-window-stable/Price.lean",
    "ForkFlow": "claim-window-stable/ForkFlow.lean",
    "OldNumerator": "claim-window-odd-blocks/OldNumerator.lean",
    "Unknown": "claim-window-settling/Unknown.lean",
    "Lower": "claim-window-settling/Lower.lean",
    "Dichotomy": "claim-window-settling/Dichotomy.lean",
    "Cleared": "claim-window-settling/Cleared.lean",
    "Clocks": "claim-window-delay/Clocks.lean",
    "Tighter": "claim-window-odd-blocks/Tighter.lean",
    "Savings": "claim-window-odd-blocks/Savings.lean",
    "FourTimes": "claim-window-odd-blocks/FourTimes.lean",
    "LcmBand": "claim-window-odd-blocks/LcmBand.lean",
    "OddFrontier": "claim-window-odd-blocks/OddFrontier.lean"
}
MODULES=list(PRIOR)+"TopTerm Consecutive Stretch SignedRows Anchor Span Outside Intervals Resolution Private Cutoff Pattern Rounding ExactPrice WholeRows OneStep LastCases CountHandoff FibrePrice TwentySeven FixedCases Quotes Between ByExponent Outcomes AmpAudit Actual TablePrices CensusPrice PricesAudit".split()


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
    with tempfile.TemporaryDirectory(prefix="anchors-") as tmp:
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
            if m=="PricesAudit":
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
        proof=d/"anchors.ndjson"
        with proof.open("xb") as out:
            subprocess.run(["leanexport","PricesAudit","--",*NAMES],env=env,cwd=d,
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
