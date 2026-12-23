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
NAMES="""Window.Growing.tail_eq
Window.Growing.coprime
Window.Growing.cycle_positive
Window.Growing.odd_repeat
Window.Growing.finite_test
Window.Growing.periodic_exponents
Window.Growing.accepted_multiples
Window.Growing.complete_residues
Window.Growing.high_cap
Window.Growing.step_positive
Window.Growing.power_repeat
Window.Growing.both_repeat
Window.Growing.both_targets
Window.Growing.upper
Window.Growing.floor_bound
Window.Growing.fit
Window.Growing.lengths
Window.Growing.enough
Window.Growing.attainable_iff
Window.Growing.inside
Window.Growing.location
Window.Growing.tower
Window.Growing.fixed_ceiling
Window.Growing.one_count_iff
Window.Growing.exact_one
Window.Growing.combined_limit
Window.Growing.sharp_split
Window.Growing.echo_front
Window.Growing.hit_front
Window.Growing.lower_shift
Window.Growing.large_shift
Window.Growing.large_count
Window.Growing.upper_shift
Window.Growing.fourth
Window.Growing.room_front
Window.Growing.round_error
Window.Growing.half_unit
Window.Growing.earlier_impossible
Window.Growing.unique_center
Window.Growing.scale_error
Window.Growing.center_pos
Window.Growing.locked
Window.Growing.one_candidate
Window.Growing.odd_floor
Window.Growing.no_alignment
Window.Growing.forbidden_pair
Window.Growing.forced_miss
Window.Growing.down
Window.Growing.one_budget
Window.Growing.low_budget
Window.Growing.edge
Window.Growing.all_residues_rate
Window.Growing.available_multiples
Window.Growing.too_much
Window.Growing.above_rate
Window.Growing.one_too_fast
Window.Growing.exact_rate
Window.Growing.same_exponent
Window.Growing.all_needed
Window.Growing.one_period
Window.Growing.classification
Window.Growing.standard_rate
Window.Growing.canRead_iff
Window.Growing.decide_rate
Window.Growing.mod_coprime
Window.Growing.joint
Window.Growing.same_cycle
Window.Growing.valid_rate
Window.Growing.three_odd
Window.Growing.four_odd
Window.Growing.three_free
Window.Growing.three_ways
Window.Growing.three_rate
Window.Growing.bad_three
Window.Growing.excludes
Window.Growing.period29
Window.Growing.attainable29
Window.Growing.four_iff
Window.Growing.hit24
Window.Growing.shift29
Window.Growing.finite_stride
Window.Growing.clean_steps
Window.Growing.exact_four_rate
Window.Growing.three_price
Window.Growing.four_price
Window.Growing.at_three
Window.Growing.at_four
Window.Growing.room_width
Window.Growing.next_exact
Window.Growing.next_echo
Window.Growing.one_step_control
Window.Growing.weaken
Window.Growing.lift_view
Window.Growing.menu_rate
Window.Growing.factor_view
Window.Growing.unbounded_choices
Window.Growing.old_loss
Window.Growing.impossible_length
Window.Growing.new_bits
Window.Growing.new_match
Window.Growing.crosses
Window.Growing.named_prices
Window.Growing.either_misses
Window.Growing.all_classes
Window.Growing.all_three
Window.Growing.period_examples
Window.Growing.read_plus
Window.Growing.read_times
Window.Growing.read_prod
Window.Growing.read_pair
Window.Growing.read_equation
Window.Growing.mass_plus
Window.Growing.mass_times
Window.Growing.mass_prod
Window.Growing.pack_plus
Window.Growing.pack_times
Window.Growing.pack_prod
Window.Growing.inject_zero
Window.Growing.plan_mass
Window.Growing.plan_packed
Window.Growing.checked_plan
Window.Growing.factor_list
Window.Growing.sweep_sound
Window.Growing.all_residues
Window.Growing.rows8191x1
Window.Growing.rows8191x2
Window.Growing.rows131071x1
Window.Growing.rows131071x2
Window.Growing.rows524287x1
Window.Growing.rows524287x2
Window.Growing.listed_joint
Window.Growing.follows_min
Window.Growing.after_gap
Window.Growing.count_at
Window.Growing.no_room
Window.Growing.bit_split
Window.Growing.all_endings
Window.Growing.low_list
Window.Growing.pay_low
Window.Growing.at_three_bits
Window.Growing.at_ninety_two
Window.Growing.list_three
Window.Growing.old_places
Window.Growing.new_places
Window.Growing.small_pair
Window.Growing.add_places
Window.Growing.latestA
Window.Growing.latestB
Window.Growing.latestC
Window.Growing.table_size
Window.Growing.fail_old
Window.Growing.fail_new
Window.Growing.fail_four
Window.Growing.testified
Window.Growing.all_under
Window.Growing.exact_budget
Window.Growing.worksA
Window.Growing.boundaryA
Window.Growing.worksB
Window.Growing.boundaryB
Window.Growing.worksC
Window.Growing.boundaryC
Window.Growing.extend_list
Window.Growing.verified
Window.Growing.impossible
Window.Growing.level3
Window.Growing.level92
Window.Growing.level4
Window.Growing.level10
Window.Growing.level11
Window.Growing.level15
Window.Growing.level34
Window.Growing.level48
Window.Growing.level79
Window.Growing.level82
Window.Growing.level94
Window.Growing.level95
Window.Growing.level109
Window.Growing.level114
Window.Growing.level129
Window.Growing.restA
Window.Growing.skipA4
Window.Growing.skipA10
Window.Growing.skipA11
Window.Growing.skipA34
Window.Growing.skipA48
Window.Growing.skipA109
Window.Growing.skipA114
Window.Growing.skipA129
Window.Growing.everyA
Window.Growing.restB
Window.Growing.skipB11
Window.Growing.skipB15
Window.Growing.skipB79
Window.Growing.skipB82
Window.Growing.everyB
Window.Growing.restC
Window.Growing.skipC94
Window.Growing.skipC95
Window.Growing.everyC
Window.Growing.exact_misses
Window.Growing.every_miss
Window.Growing.seventeen
Window.Growing.controls""".split()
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
 "OddMultiple": "claim-window-thirteen/OddMultiple.lean",
 "OddRows": "claim-window-thirteen/OddRows.lean",
 "Pulse": "claim-window-sixteen/Pulse.lean",
 "Column": "claim-window-sixteen/Column.lean",
 "Period": "claim-window-sixteen/Period.lean",
 "Inverse": "claim-window-sixteen/Inverse.lean",
 "FalseAlarms": "claim-window-shorter/FalseAlarms.lean",
 "SmallSteps": "claim-window-shorter/SmallSteps.lean",
 "LeadingDigits": "claim-window-shorter/LeadingDigits.lean",
 "TwoRowsSameView": "claim-window-shorter/TwoRowsSameView.lean"
}
MODULES=list(PRIOR)+"OddCycle TwoIntervals MovingWindow ExactOne CenterWindow Fourth LockedCenter LowGuard SharedBudget CompleteRate Joint TwentyNine OneStepAway AnyModulus NextExponent RemainderList Packed AllResidues Odd8191x1 Odd8191x2 Odd131071x1 Odd131071x2 Odd524287x1 Odd524287x2 Catalog LowList LowNumbers OddTables LastSplits BySplit BoundaryA BoundaryB BoundaryC CheckSplits DeepEndings LastA LastB LastC SplitTotals GrowthAudit".split()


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
    with tempfile.TemporaryDirectory(prefix="growing-") as tmp:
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
            if m=="GrowthAudit":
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
        proof=d/"growing.ndjson"
        with proof.open("xb") as out:
            subprocess.run(["leanexport","GrowthAudit","--",*NAMES],env=env,cwd=d,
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
