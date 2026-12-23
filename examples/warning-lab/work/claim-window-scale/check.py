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
NAMES="""Window.Scale.halve
Window.Scale.differentiate
Window.Scale.jet_zero
Window.Scale.alternate
Window.Scale.half_row
Window.Scale.pay_alt
Window.Scale.odd_second
Window.Scale.matching_input
Window.Scale.remove_top
Window.Scale.congruent
Window.Scale.scaled_parity
Window.Scale.factorial_step
Window.Scale.entire
Window.Scale.rest_even
Window.Scale.final_odd
Window.Scale.parity_value
Window.Scale.odd_on_grid
Window.Scale.split_factorial
Window.Scale.part_spec
Window.Scale.other_odd
Window.Scale.old_power
Window.Scale.drop_odd
Window.Scale.cancel_other
Window.Scale.covers
Window.Scale.lift
Window.Scale.clears_part
Window.Scale.indispensable
Window.Scale.odd_case
Window.Scale.cross_symm
Window.Scale.self_cross
Window.Scale.new_factor
Window.Scale.no_factors
Window.Scale.duplicate
Window.Scale.lower_terms
Window.Scale.template
Window.Scale.double_change
Window.Scale.first
Window.Scale.template_lift
Window.Scale.fits_at
Window.Scale.fit_all
Window.Scale.even_case
Window.Scale.cost
Window.Scale.clears_iff
Window.Scale.odd_test
Window.Scale.grid_odd
Window.Scale.grid_test
Window.Scale.cheapest
Window.Scale.budget_ok
Window.Scale.scale_eq
Window.Scale.kept
Window.Scale.tight
Window.Scale.extra_unit
Window.Scale.fitted_row
Window.Scale.even_bonus
Window.Scale.on_grid
Window.Scale.scale_table
Window.Scale.tested_odd
Window.Scale.exact_for_eighteen
Window.Scale.multiply
Window.Scale.same_head
Window.Scale.square_unique
Window.Scale.canonical
Window.Scale.scaled_fit
Window.Scale.any_fit_iff
Window.Scale.constant_stops
Window.Scale.sum_stops
Window.Scale.linear_stops
Window.Scale.peel
Window.Scale.stops
Window.Scale.propagate
Window.Scale.row_iff
Window.Scale.test_iff
Window.Scale.exact_grid
Window.Scale.uniform_odd
Window.Scale.row18
Window.Scale.row20
Window.Scale.row16
Window.Scale.fixed_divisor
Window.Scale.some_value
Window.Scale.common_pos
Window.Scale.credit_iff
Window.Scale.credit_at
Window.Scale.no_more
Window.Scale.credit_exact
Window.Scale.guaranteed
Window.Scale.sharp_odd
Window.Scale.common_table
Window.Scale.head_band
Window.Scale.dominates
Window.Scale.bands
Window.Scale.strict_ratio
Window.Scale.deep
Window.Scale.less
Window.Scale.accurate
Window.Scale.closer
Window.Scale.trim
Window.Scale.strips
Window.Scale.cheaper
Window.Scale.coincide
Window.Scale.impossible
Window.Scale.separation
Window.Scale.same_parity
Window.Scale.price_exists
Window.Scale.ready_exists
Window.Scale.pay
Window.Scale.linear_pay
Window.Scale.higher
Window.Scale.floor_margin
Window.Scale.lower
Window.Scale.upper
Window.Scale.sharp_spread
Window.Scale.inc
Window.Scale.distinguish
Window.Scale.separate
Window.Scale.two_max
Window.Scale.room
Window.Scale.later
Window.Scale.eventual
Window.Scale.count_two
Window.Scale.reconstruct
Window.Scale.setup18
Window.Scale.setup20
Window.Scale.move_up
Window.Scale.room18
Window.Scale.room20
Window.Scale.too_long
Window.Scale.limits_of_test
Window.Scale.initial_done
Window.Scale.farther
Window.Scale.across
Window.Scale.gap18
Window.Scale.gap20
Window.Scale.first_opposite
Window.Scale.end18
Window.Scale.end20
Window.Scale.two18
Window.Scale.two20""".split()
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
    "CenterShift": "claim-window-tilt/CenterShift.lean",
    "ToCount": "claim-window-tilt/ToCount.lean",
    "TwoRows": "claim-window-even-roots/TwoRows.lean",
    "Halves": "claim-window-even-roots/Halves.lean",
    "SquareFit": "claim-window-even-roots/SquareFit.lean",
    "Leftover": "claim-window-even-roots/Leftover.lean",
    "TailSize": "claim-window-even-roots/TailSize.lean",
    "Allowance": "claim-window-even-roots/Allowance.lean",
    "NextInteger": "claim-window-even-roots/NextInteger.lean",
    "FirstTerms": "claim-window-tilt/FirstTerms.lean",
    "TurnAt": "claim-window-tilt/TurnAt.lean",
    "CoefficientBound": "claim-window-tilt/CoefficientBound.lean",
    "TailControl": "claim-window-tilt/TailControl.lean",
    "Direction": "claim-window-tilt/Direction.lean",
    "NoDoubling": "claim-window-tilt/NoDoubling.lean",
    "Spacing": "claim-window-tilt/Spacing.lean",
    "Residues": "claim-window-tilt/Residues.lean",
    "Horner": "claim-window-tilt/Horner.lean",
    "Bands": "claim-window-tilt/Bands.lean",
    "VerifiedBands": "claim-window-tilt/VerifiedBands.lean",
    "ThresholdsHere": "claim-window-tilt/ThresholdsHere.lean",
    "RootGap": "claim-window-tilt/RootGap.lean",
    "Grid": "claim-window-tilt/Grid.lean",
    "Divisor": "claim-window-tilt/Divisor.lean",
    "PayGap": "claim-window-tilt/PayGap.lean",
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
    "Reach16": "claim-window-sixteen/Reach16.lean",
    "FourScales": "claim-window-tilt/FourScales.lean",
    "ExponentSpace": "claim-window-tilt/ExponentSpace.lean",
    "BinaryLength": "claim-window-tilt/BinaryLength.lean",
    "TaggedWindows": "claim-window-tilt/TaggedWindows.lean",
    "BitWindows": "claim-window-tilt/BitWindows.lean",
    "InTheDigits": "claim-window-even-roots/InTheDigits.lean",
    "ExactSquare": "claim-window-even-roots/ExactSquare.lean",
    "PascalError": "claim-window-two-readings/PascalError.lean",
    "Curvature": "claim-window-two-readings/Curvature.lean",
    "TwoReadings": "claim-window-two-readings/TwoReadings.lean",
    "LinearClass": "claim-window-two-readings/LinearClass.lean",
    "Route": "claim-window-two-readings/Route.lean",
    "Scan": "claim-window-two-readings/Scan.lean",
    "BlockRing": "claim-window-odd-blocks/BlockRing.lean",
    "HarmonicPair": "claim-window-odd-blocks/HarmonicPair.lean",
    "Harmonic": "claim-window-odd-blocks/Harmonic.lean",
    "BlockProduct": "claim-window-odd-blocks/BlockProduct.lean",
    "Perturb": "claim-window-odd-blocks/Perturb.lean",
    "Meter": "claim-window-odd-blocks/Meter.lean",
    "Depth": "claim-window-odd-blocks/Depth.lean",
    "OldNumerator": "claim-window-odd-blocks/OldNumerator.lean",
    "Tighter": "claim-window-odd-blocks/Tighter.lean",
    "FindAll": "claim-window-two-readings/FindAll.lean",
    "BitBudget": "claim-window-even-roots/BitBudget.lean",
    "LargerRows": "claim-window-even-roots/LargerRows.lean",
    "BothColors": "claim-window-even-roots/BothColors.lean",
    "Early": "claim-window-even-roots/Early.lean",
    "Words": "claim-window-even-roots/Words.lean",
    "Digits18E": "claim-window-even-roots/Digits18E.lean",
    "Digits18O": "claim-window-even-roots/Digits18O.lean",
    "Digits20E": "claim-window-even-roots/Digits20E.lean",
    "Digits20O": "claim-window-even-roots/Digits20O.lean",
    "BothLimits": "claim-window-even-roots/BothLimits.lean"
}
MODULES=list(PRIOR)+"Balanced EveryOther JetParity LastOdd TwoPart PairedFactors NoDenominator ExactScale GridPrice UniqueFit Consecutive CheckGrid Content Sixths Sharper Overlap NoOverlap Prices FactorialMargin LengthWindow Intervals Measured Further Boundary ScaleAudit".split()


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
    with tempfile.TemporaryDirectory(prefix="scale-") as tmp:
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
            if m=="ScaleAudit":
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
        proof=d/"scale.ndjson"
        with proof.open("xb") as out:
            subprocess.run(["leanexport","ScaleAudit","--",*NAMES],env=env,cwd=d,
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
