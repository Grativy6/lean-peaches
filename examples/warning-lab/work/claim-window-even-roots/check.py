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
NAMES="""Window.EvenRoot.only_zero
Window.EvenRoot.no_ratio
Window.EvenRoot.first_two
Window.EvenRoot.not_a_square
Window.EvenRoot.start_one
Window.EvenRoot.earlier
Window.EvenRoot.endpoints
Window.EvenRoot.carry
Window.EvenRoot.even_terms
Window.EvenRoot.fitted
Window.EvenRoot.positive_scale
Window.EvenRoot.top
Window.EvenRoot.left_out
Window.EvenRoot.fixed_product
Window.EvenRoot.conv_short
Window.EvenRoot.square_form
Window.EvenRoot.residual_value
Window.EvenRoot.vanishes
Window.EvenRoot.nonzero
Window.EvenRoot.skip_spec
Window.EvenRoot.first_error
Window.EvenRoot.enough_money
Window.EvenRoot.bound
Window.EvenRoot.off_head
Window.EvenRoot.half_unit
Window.EvenRoot.signed
Window.EvenRoot.mass_positive
Window.EvenRoot.slack_positive
Window.EvenRoot.ready
Window.EvenRoot.main_term
Window.EvenRoot.sign
Window.EvenRoot.error_bound
Window.EvenRoot.precision_paid
Window.EvenRoot.ready_at
Window.EvenRoot.neighbor
Window.EvenRoot.amount
Window.EvenRoot.floor_rule
Window.EvenRoot.low_word
Window.EvenRoot.drop
Window.EvenRoot.split_word
Window.EvenRoot.last_digits
Window.EvenRoot.forced_digits
Window.EvenRoot.color
Window.EvenRoot.tagged
Window.EvenRoot.apart
Window.EvenRoot.imperfect
Window.EvenRoot.standard_choose
Window.EvenRoot.formula
Window.EvenRoot.price
Window.EvenRoot.exponent_room
Window.EvenRoot.excludes
Window.EvenRoot.extend
Window.EvenRoot.overhead_pays
Window.EvenRoot.at_length
Window.EvenRoot.appears
Window.EvenRoot.growing
Window.EvenRoot.stop_if
Window.EvenRoot.two_setup
Window.EvenRoot.two_clear
Window.EvenRoot.carry_ninety
Window.EvenRoot.all_zero_word
Window.EvenRoot.all_zero_patch
Window.EvenRoot.rejects_it_anyway
Window.EvenRoot.zero_boundary
Window.EvenRoot.colors
Window.EvenRoot.sign18
Window.EvenRoot.sign20
Window.EvenRoot.start18
Window.EvenRoot.start20
Window.EvenRoot.early18
Window.EvenRoot.early20
Window.EvenRoot.exact_test
Window.EvenRoot.pass18_0
Window.EvenRoot.pass18_1
Window.EvenRoot.pass20_0
Window.EvenRoot.one_at_32
Window.EvenRoot.pass20_1
Window.EvenRoot.screen
Window.EvenRoot.ready18
Window.EvenRoot.ready20
Window.EvenRoot.hit18
Window.EvenRoot.hit20
Window.EvenRoot.both
Window.EvenRoot.cap_by_length
Window.EvenRoot.lengths
Window.EvenRoot.warning_price
Window.EvenRoot.all_powers
Window.EvenRoot.singleton_bit
Window.EvenRoot.sole_window
Window.EvenRoot.at_most
Window.EvenRoot.binary_address
Window.EvenRoot.patch_iff
Window.EvenRoot.lost
Window.EvenRoot.recovered""".split()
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
    "FindAll": "claim-window-two-readings/FindAll.lean"
}
MODULES=list(PRIOR)+"TwoRows Halves SquareFit Leftover TailSize Allowance NextInteger InTheDigits ExactSquare BitBudget LargerRows BothColors Early Words Digits18E Digits18O Digits20E Digits20O BothLimits FalseBell EvenAudit".split()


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
    with tempfile.TemporaryDirectory(prefix="even-") as tmp:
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
            if m=="EvenAudit":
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
        proof=d/"even.ndjson"
        with proof.open("xb") as out:
            subprocess.run(["leanexport","EvenAudit","--",*NAMES],env=env,cwd=d,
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
