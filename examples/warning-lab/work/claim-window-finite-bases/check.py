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
NAMES="""Window.Menu.linear_plus
Window.Menu.linear_scale
Window.Menu.increasing
Window.Menu.cast_poly
Window.Menu.cast_slope
Window.Menu.polynomial
Window.Menu.around
Window.Menu.inverse_of
Window.Menu.Room.movable
Window.Menu.Room.paid
Window.Menu.Room.exact_update
Window.Menu.Room.index_eq
Window.Menu.Room.solution
Window.Menu.Room.hits
Window.Menu.Room.agrees
Window.Menu.first_bit
Window.Menu.binary_hit
Window.Menu.binary_agrees
Window.Menu.transports
Window.Menu.tail_odd
Window.Menu.off_binary
Window.Menu.odd_room
Window.Menu.Room.unbounded
Window.Menu.Room.together
Window.Menu.Room.Fits.binary_ok
Window.Menu.Room.Fits.exact
Window.Menu.Room.Fits.coherent
Window.Menu.Room.sequence
Window.Menu.miss
Window.Menu.above_row
Window.Menu.Room.copies
Window.Menu.Room.returns
Window.Menu.progression
Window.Menu.around_half
Window.Menu.past_all
Window.Menu.beyond
Window.Menu.beyond_half
Window.Menu.weaker
Window.Menu.true_small
Window.Menu.history_iff
Window.Menu.trust_iff
Window.Menu.divides
Window.Menu.Panel.big
Window.Menu.History.project
Window.Menu.matches_pass
Window.Menu.allows_real
Window.Menu.no_finite_panel
Window.Menu.false_along
Window.Menu.exact_panel
Window.Menu.exact_fresh
Window.Menu.enough
Window.Menu.bit_works
Window.Menu.shadow
Window.Menu.echo_eq
Window.Menu.echo_full
Window.Menu.echo_high
Window.Menu.echo_misses
Window.Menu.echo_history
Window.Menu.one_bit_exact
Window.Menu.checked
Window.Menu.escape
Window.Menu.returns_bounded
Window.Menu.predicts_all
Window.Menu.Place.scaled
Window.Menu.Place.at_index
Window.Menu.Place.coarse
Window.Menu.Place.unroll
Window.Menu.Place.responsive
Window.Menu.stretch_read
Window.Menu.uncons
Window.Menu.Place.base
Window.Menu.Place.turn
Window.Menu.Place.first_form
Window.Menu.Place.unit
Window.Menu.Place.ordinary
Window.Menu.Place.term2
Window.Menu.Place.reduces
Window.Menu.Place.second_form
Window.Menu.Place.linear_case
Window.Menu.Place.recovers
Window.Menu.Place.folded
Window.Menu.seven_valid
Window.Menu.product_seven
Window.Menu.timed
Window.Menu.seven_units
Window.Menu.missing67
Window.Menu.simultaneous
Window.Menu.period_link
Window.Menu.one_digit
Window.Menu.seven_forever
Window.Menu.Lens.same
Window.Menu.Lens.test
Window.Menu.Lens.early
Window.Menu.Lens.first
Window.Menu.Lens.sharp
Window.Menu.Lens.only
Window.Menu.Lens.repeat_check
Window.Menu.small_table
Window.Menu.small_gate
Window.Menu.middle_table
Window.Menu.switches
Window.Menu.middle_gate
Window.Menu.far_table
Window.Menu.far_gate
Window.Menu.first18
Window.Menu.all18
Window.Menu.first22
Window.Menu.recovery22
Window.Menu.recovery26
Window.Menu.bend22
Window.Menu.all22
Window.Menu.Place.flat_stable
Window.Menu.Place.trim
Window.Menu.Place.limited
Window.Menu.Place.two
Window.Menu.depth2_18
Window.Menu.third18
Window.Menu.reuse22
Window.Menu.reuse26
Window.Menu.late_loss
Window.Menu.other_base
Window.Menu.second_lens
Window.Menu.grows_clock
Window.Menu.enough_time
Window.Menu.play
Window.Menu.supports
Window.Menu.forever
Window.Menu.seven_ledgers
Window.Menu.lift_row
Window.Menu.limit""".split()
ALLOWED={"propext","Classical.choice","Quot.sound"}
PRIOR={
 "StepUnit": "claim-window-nineteen/StepUnit.lean",
 "Capacity": "claim-window-wisp/model/Capacity.lean",
 "KSwaps": "claim-window-k-swaps/KSwaps.lean",
 "Seven": "claim-window-warning/Seven.lean",
 "Warnings": "claim-window-warning/Warnings.lean",
 "FiveSwaps": "claim-window-five/FiveSwaps.lean",
 "SevenSwaps": "claim-window-seven/SevenSwaps.lean",
 "OddLimit": "claim-window-seven/OddLimit.lean",
 "NineSwaps": "claim-window-nine/NineSwaps.lean",
 "CenterShift": "claim-window-tilt/CenterShift.lean",
 "ToCount": "claim-window-tilt/ToCount.lean",
 "FirstTerms": "claim-window-tilt/FirstTerms.lean",
 "TurnAt": "claim-window-tilt/TurnAt.lean",
 "CoefficientBound": "claim-window-tilt/CoefficientBound.lean",
 "TailControl": "claim-window-tilt/TailControl.lean",
 "Direction": "claim-window-tilt/Direction.lean",
 "NoDoubling": "claim-window-tilt/NoDoubling.lean",
 "Spacing": "claim-window-tilt/Spacing.lean",
 "Residues": "claim-window-tilt/Residues.lean",
 "Horner": "claim-window-tilt/Horner.lean",
 "CurveChange": "claim-window-nineteen/CurveChange.lean",
 "SquareChart": "claim-window-nineteen/SquareChart.lean",
 "Heights": "claim-window-finite/Heights.lean",
 "Reduction": "claim-window-finite/Reduction.lean",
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
 "ForkFlow": "claim-window-stable/ForkFlow.lean",
 "OldNumerator": "claim-window-odd-blocks/OldNumerator.lean",
 "Unknown": "claim-window-settling/Unknown.lean",
 "Lower": "claim-window-settling/Lower.lean",
 "Dichotomy": "claim-window-settling/Dichotomy.lean",
 "Cleared": "claim-window-settling/Cleared.lean",
 "Critical": "claim-window-settling/Critical.lean",
 "Centre": "claim-window-settling/Centre.lean",
 "SharpLine": "claim-window-settling/SharpLine.lean",
 "Equivalence": "claim-window-settling/Equivalence.lean",
 "Readout": "claim-window-settling/Readout.lean",
 "Differences": "claim-window-ladders/Differences.lean",
 "LastDigits": "claim-window-ladders/LastDigits.lean",
 "ShortBands": "claim-window-ladders/ShortBands.lean",
 "Accumulation": "claim-window-finite/Accumulation.lean",
 "Minimal": "claim-window-finite/Minimal.lean",
 "TaylorPoint": "claim-window-finite/TaylorPoint.lean",
 "Wronskian": "claim-window-finite/Wronskian.lean",
 "BoxCollision": "claim-window-finite/BoxCollision.lean",
 "Auxiliary": "claim-window-finite/Auxiliary.lean",
 "Bill": "claim-window-finite/Bill.lean",
 "Nonvanishing": "claim-window-finite/Nonvanishing.lean",
 "Divisibility": "claim-window-finite/Divisibility.lean",
 "Neighbours": "claim-window-finite/Neighbours.lean",
 "TwoHits": "claim-window-finite/TwoHits.lean",
 "LastHit": "claim-window-finite/LastHit.lean",
 "FalseAlarms": "claim-window-shorter/FalseAlarms.lean",
 "SmallSteps": "claim-window-shorter/SmallSteps.lean",
 "LeadingDigits": "claim-window-shorter/LeadingDigits.lean",
 "OddCycle": "claim-window-growing/OddCycle.lean"
}
MODULES=list(PRIOR)+"Anchor OddRoom BinaryRoom Together Returning Beyond EveryMenu HighBit Tether AtAddress SlowStep SevenBases Switch LostDigit Recovery OneMoreChoice Schedules MenuAudit".split()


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


def verify(skip_export=False,controls=False):
    files=json.loads((ROOT/"pins.json").read_bytes())
    need(files==pins(),"Changed source bytes")
    print("Matched",len(files),"source files",flush=True)
    with tempfile.TemporaryDirectory(prefix="menu-") as tmp:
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
            report=run("lean","-j1","-s65536","-DwarningAsError=true","-o",m+".olean",file)
            if m=="MenuAudit":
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
        if controls:
            local=d/"tests"
            local.mkdir()
            subprocess.run(["bash",str(ROOT/"controls.sh")],env=dict(env,TESTDIR=str(local)),
                           cwd=local,timeout=300,check=True,stdin=subprocess.DEVNULL)
        if skip_export:return result
        proof=d/"menu.ndjson"
        with proof.open("xb") as out:
            subprocess.run(["leanexport","MenuAudit","--",*NAMES],env=env,cwd=d,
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
    print("PASS",len(NAMES),"targets with",len(record.get("readers",[])),"export readers")
