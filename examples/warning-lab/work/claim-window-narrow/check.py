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
NAMES="""Window.Narrow.distance_pos
Window.Narrow.weighted_term
Window.Narrow.flat_sample
Window.Narrow.mixed_bound
Window.Narrow.last_value
Window.Narrow.step
Window.Narrow.extends_zero
Window.Narrow.extend_mod
Window.Narrow.amount
Window.Narrow.depth
Window.Narrow.residue
Window.Narrow.under_iff
Window.Narrow.stable
Window.Narrow.strict_depth
Window.Narrow.norm_iff
Window.Narrow.reversal
Window.Narrow.separated_bound
Window.Narrow.width
Window.Narrow.lower
Window.Narrow.parent
Window.Narrow.hit_mixed
Window.Narrow.open_iff
Window.Narrow.shut
Window.Narrow.along_class
Window.Narrow.test_exact
Window.Narrow.only_first
Window.Narrow.open_zero
Window.Narrow.two_halves
Window.Narrow.split_iff
Window.Narrow.active_iff
Window.Narrow.active_lt
Window.Narrow.distinct
Window.Narrow.narrow
Window.Narrow.bands
Window.Narrow.include_hit
Window.Narrow.sample_low
Window.Narrow.sample_exact
Window.Narrow.get_start
Window.Narrow.get_both
Window.Narrow.child
Window.Narrow.expand_exact
Window.Narrow.keep_exact
Window.Narrow.ring_exact
Window.Narrow.split_full
Window.Narrow.here_full
Window.Narrow.report_exact
Window.Narrow.found_exact
Window.Narrow.solve_iff
Window.Narrow.report_size
Window.Narrow.batch_rows
Window.Narrow.same_step
Window.Narrow.replay
Window.Narrow.read_same
Window.Narrow.within
Window.Narrow.batch_unique
Window.Narrow.limited
Window.Narrow.once
Window.Narrow.batch_size
Window.Narrow.exact_queries
Window.Narrow.work_bound
Window.Narrow.price
Window.Narrow.work_range
Window.Narrow.refined
Window.Narrow.all_odd
Window.Narrow.ordinary
Window.Narrow.ordinary_odd
Window.Narrow.cubic
Window.Narrow.odd_contract
Window.Narrow.address
Window.Narrow.count_size
Window.Narrow.zero_size
Window.Narrow.decode
Window.Narrow.tag_size
Window.Narrow.received
Window.Narrow.fixed_width
Window.Narrow.all_small
Window.Narrow.sorted_active
Window.Narrow.sorted_report
Window.Narrow.sorted_found
Window.Narrow.strictly_sorted
Window.Narrow.no_repeat
Window.Narrow.count_bound
Window.Narrow.hit_bound
Window.Narrow.initial
Window.Narrow.early
Window.Narrow.flip
Window.Narrow.lifted_id
Window.Narrow.lifted_lt
Window.Narrow.lifted_zero
Window.Narrow.lifted_active
Window.Narrow.lifted_unique
Window.Narrow.exact_set
Window.Narrow.two_enough
Window.Narrow.tight
Window.Narrow.exact_work
Window.Narrow.price_attained
Window.Narrow.diagonal
Window.Narrow.congr_sum
Window.Narrow.coefficients
Window.Narrow.constant_sum
Window.Narrow.steady
Window.Narrow.prefix_test
Window.Narrow.add_series
Window.Narrow.base_value
Window.Narrow.large
Window.Narrow.enriched
Window.Narrow.baseline
Window.Narrow.blank
Window.Narrow.baseline_reply
Window.Narrow.blind
Window.Narrow.indistinguishable
Window.Narrow.price_of_unknown
Window.Narrow.trap
Window.Narrow.missed_halfway
Window.Narrow.blind_power
Window.Narrow.edge
Window.Narrow.two_hits
Window.Narrow.complete_three
Window.Narrow.complete_five
Window.Narrow.seventeen
Window.Narrow.seventeen_refined
Window.Narrow.sixteen
Window.Narrow.flag_at
Window.Narrow.finish_at
Window.Narrow.last_band
Window.Narrow.inside_iff
Window.Narrow.is_fresh
Window.Narrow.bounded
Window.Narrow.part_of_batch
Window.Narrow.subset_next
Window.Narrow.in_once
Window.Narrow.flag_same
Window.Narrow.closed_replay
Window.Narrow.extra_size
Window.Narrow.later_ledger
Window.Narrow.clipped
Window.Narrow.budget
Window.Narrow.slot_limits
Window.Narrow.timing
Window.Narrow.book_iff
Window.Narrow.all_inside
Window.Narrow.inside_price
Window.Narrow.no_outside
Window.Narrow.stop_seventeen
Window.Narrow.any_cut
Window.Narrow.bill
Window.Narrow.charge
Window.Narrow.remote_finish
Window.Narrow.no_tail
Window.Narrow.exact_dyadic_cost
Window.Narrow.in_range_seventeen""".split()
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
    "Differences": "claim-window-ladders/Differences.lean",
    "LastDigits": "claim-window-ladders/LastDigits.lean",
    "ShortBands": "claim-window-ladders/ShortBands.lean",
    "DoubleLog": "claim-window-ladders/DoubleLog.lean",
    "OldNumerator": "claim-window-odd-blocks/OldNumerator.lean",
    "Tighter": "claim-window-odd-blocks/Tighter.lean",
    "Savings": "claim-window-odd-blocks/Savings.lean",
    "FourTimes": "claim-window-odd-blocks/FourTimes.lean",
    "LcmBand": "claim-window-odd-blocks/LcmBand.lean",
    "OddFrontier": "claim-window-odd-blocks/OddFrontier.lean"
}
MODULES=list(PRIOR)+"WeightedBound FlatRows Mixed Probe Frontier Cache Reader Ledger PriceTag TagSize Ordered Tight Triangular Shortfall Findings NarrowAudit LastStrip InBounds Border Stopping CutPrice FullAudit".split()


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
    with tempfile.TemporaryDirectory(prefix="narrow-") as tmp:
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
            if m=="FullAudit":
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
        proof=d/"narrow.ndjson"
        with proof.open("xb") as out:
            subprocess.run(["leanexport","FullAudit","--",*NAMES],env=env,cwd=d,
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
