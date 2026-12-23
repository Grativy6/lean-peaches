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
NAMES="""Window.FiniteHits.point
Window.FiniteHits.escapes
Window.FiniteHits.factor_twos
Window.FiniteHits.common
Window.FiniteHits.pure_power
Window.FiniteHits.two_rows
Window.FiniteHits.minimal
Window.FiniteHits.simple
Window.FiniteHits.arbitrarily_close
Window.FiniteHits.visible_slope
Window.FiniteHits.take_out
Window.FiniteHits.step_large
Window.FiniteHits.hit_size
Window.FiniteHits.neighbours
Window.FiniteHits.at_mul
Window.FiniteHits.at_sub
Window.FiniteHits.at_const
Window.FiniteHits.at_derivative
Window.FiniteHits.at_coeff
Window.FiniteHits.at_zero
Window.FiniteHits.at_one
Window.FiniteHits.anchor
Window.FiniteHits.vanish_dvd
Window.FiniteHits.strip_point
Window.FiniteHits.full_degree
Window.FiniteHits.not_linear
Window.FiniteHits.wr_translate
Window.FiniteHits.wr_at
Window.FiniteHits.wr_point
Window.FiniteHits.wr_flat
Window.FiniteHits.wr_degrees
Window.FiniteHits.proportional
Window.FiniteHits.diagonal_vanish
Window.FiniteHits.wr_nonzero
Window.FiniteHits.wr_degree
Window.FiniteHits.wr_global
Window.FiniteHits.degree_bill
Window.FiniteHits.wr_bound
Window.FiniteHits.nonvanishing
Window.FiniteHits.hasse_C_mul
Window.FiniteHits.low_terms
Window.FiniteHits.value_divides
Window.FiniteHits.binary_divides
Window.FiniteHits.Box.add
Window.FiniteHits.Box.sub
Window.FiniteHits.Box.widen
Window.FiniteHits.Box.scale
Window.FiniteHits.Box.shift
Window.FiniteHits.Box.hasse
Window.FiniteHits.Box.pair
Window.FiniteHits.Box.at_integer
Window.FiniteHits.input_height
Window.FiniteHits.reduce_step
Window.FiniteHits.reduce_all
Window.FiniteHits.code_eq
Window.FiniteHits.build_coeff
Window.FiniteHits.build_inj
Window.FiniteHits.build_box
Window.FiniteHits.capacity
Window.FiniteHits.collision
Window.FiniteHits.spare_room
Window.FiniteHits.auxiliary
Window.FiniteHits.value_size
Window.FiniteHits.scale_room
Window.FiniteHits.strict_bill
Window.FiniteHits.absolute_floor
Window.FiniteHits.choose_scale
Window.FiniteHits.final_twos
Window.FiniteHits.incompatible
Window.FiniteHits.no_accumulation
Window.FiniteHits.endless_iff
Window.FiniteHits.cutoff_iff
Window.FiniteHits.finite_iff
Window.FiniteHits.last_iff
Window.FiniteHits.last_exists
Window.FiniteHits.late
Window.FiniteHits.separate
Window.FiniteHits.same_signal
Window.FiniteHits.singles
Window.FiniteHits.period_pos
Window.FiniteHits.trace_meter
Window.FiniteHits.repeats
Window.FiniteHits.recover_iff
Window.FiniteHits.state_floor
Window.FiniteHits.state_ceiling
Window.FiniteHits.exact_states
Window.FiniteHits.private_price
Window.FiniteHits.one_more_bit
Window.FiniteHits.no_single
Window.FiniteHits.zero_states
Window.FiniteHits.finite_memory_iff
Window.FiniteHits.last_two
Window.FiniteHits.last_three
Window.FiniteHits.one_threshold
Window.FiniteHits.six_bits
Window.FiniteHits.four_bits
Window.FiniteHits.short_record""".split()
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
    "Advance": "claim-window-sixteen/Advance.lean",
    "Branches": "claim-window-binary/Branches.lean",
    "Binomial": "claim-window-binary/Binomial.lean",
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
    "BlockRing": "claim-window-odd-blocks/BlockRing.lean",
    "HarmonicPair": "claim-window-odd-blocks/HarmonicPair.lean",
    "Harmonic": "claim-window-odd-blocks/Harmonic.lean",
    "BlockProduct": "claim-window-odd-blocks/BlockProduct.lean",
    "Perturb": "claim-window-odd-blocks/Perturb.lean",
    "Meter": "claim-window-odd-blocks/Meter.lean",
    "Depth": "claim-window-odd-blocks/Depth.lean",
    "PascalError": "claim-window-two-readings/PascalError.lean",
    "Curvature": "claim-window-two-readings/Curvature.lean",
    "TwoReadings": "claim-window-two-readings/TwoReadings.lean",
    "LinearClass": "claim-window-two-readings/LinearClass.lean",
    "Route": "claim-window-two-readings/Route.lean",
    "Stable": "claim-window-two-readings/Stable.lean",
    "FullBranch": "claim-window-two-readings/FullBranch.lean",
    "Continue": "claim-window-two-readings/Continue.lean",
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
    "Centre": "claim-window-settling/Centre.lean",
    "SharpLine": "claim-window-settling/SharpLine.lean",
    "Cleared": "claim-window-settling/Cleared.lean",
    "Critical": "claim-window-settling/Critical.lean",
    "Equivalence": "claim-window-settling/Equivalence.lean",
    "Readout": "claim-window-settling/Readout.lean",
    "Differences": "claim-window-ladders/Differences.lean",
    "LastDigits": "claim-window-ladders/LastDigits.lean",
    "ShortBands": "claim-window-ladders/ShortBands.lean"
}
MODULES=list(PRIOR)+"Accumulation Minimal Neighbours TaylorPoint Wronskian Nonvanishing Divisibility Heights Reduction BoxCollision Auxiliary Bill TwoHits LastHit Signals MemoryPrice EdgeCases FiniteAudit".split()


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
    with tempfile.TemporaryDirectory(prefix="finite-") as tmp:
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
            if m=="FiniteAudit":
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
        proof=d/"finite.ndjson"
        with proof.open("xb") as out:
            subprocess.run(["leanexport","FiniteAudit","--",*NAMES],env=env,cwd=d,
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
