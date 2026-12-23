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
NAMES="""Window.Census.rectangle
Window.Census.census
Window.Census.divide
Window.Census.class_size
Window.Census.live_count
Window.Census.no_match
Window.Census.closed
Window.Census.combine_eq
Window.Census.certified
Window.Census.whole
Window.Census.fork
Window.Census.descend
Window.Census.down
Window.Census.plateau
Window.Census.identical
Window.Census.tally_exact
Window.Census.now_exact
Window.Census.first
Window.Census.unique
Window.Census.private_iff
Window.Census.settled_price
Window.Census.transfer
Window.Census.at_most_one
Window.Census.price_sum
Window.Census.settled1
Window.Census.settled2
Window.Census.settled3
Window.Census.settled4
Window.Census.settled5
Window.Census.settled6
Window.Census.settled7
Window.Census.settled8
Window.Census.settled9
Window.Census.settled10
Window.Census.settled11
Window.Census.settled12
Window.Census.settled13
Window.Census.settled14
Window.Census.settled15
Window.Census.settled16
Window.Census.settled17
Window.Census.settled18
Window.Census.mixed_formula
Window.Census.second_choice
Window.Census.opposite_bits
Window.Census.account_one
Window.Census.account
Window.Census.child_formula
Window.Census.locked_total
Window.Census.before
Window.Census.after_zero
Window.Census.after_one
Window.Census.allocation
Window.Census.twelve_cost
Window.Census.fourteen_permanent
Window.Census.seven_permanent
Window.Census.eighteen_permanent
Window.Census.three_permanent""".split()
ALLOWED={"propext","Classical.choice","Quot.sound"}
PRIOR={"Capacity":"claim-window-wisp/model/Capacity.lean","KSwaps":"claim-window-k-swaps/KSwaps.lean",
       "Seven":"claim-window-warning/Seven.lean","Warnings":"claim-window-warning/Warnings.lean",
       "FiveSwaps":"claim-window-five/FiveSwaps.lean",
       "SevenSwaps":"claim-window-seven/SevenSwaps.lean","OddLimit":"claim-window-seven/OddLimit.lean",
       "NineSwaps":"claim-window-nine/NineSwaps.lean","OddMultiple":"claim-window-thirteen/OddMultiple.lean",
       "OddRows":"claim-window-thirteen/OddRows.lean"}
for name in "Pulse Column Period Inverse Resume Handoff Gap LiftBound Advance".split():
    PRIOR[name]="claim-window-sixteen/"+name+".lean"
for name in "Branches Binomial AnyLimit AnyJump".split():
    PRIOR[name]="claim-window-binary/"+name+".lean"
for name in "Interpolation Endings CoverBound Slice FullDepth DeepCount ZeroPlaces Prices".split():
    PRIOR[name]="claim-window-cover/"+name+".lean"
for name in "BlockRing HarmonicPair Harmonic BlockProduct Perturb Meter Depth".split():
    PRIOR[name]="claim-window-odd-blocks/"+name+".lean"
for name in "PascalError Curvature TwoReadings LinearClass Route Stable FullBranch Continue".split():
    PRIOR[name]="claim-window-two-readings/"+name+".lean"
MODULES=list(PRIOR)+"Census Permanent Plateau AtLength Price ExamplesStable ForkFlow Twelfth CensusAudit".split()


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
    with tempfile.TemporaryDirectory(prefix="plateau-") as tmp:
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
            if m=="CensusAudit":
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
        proof=d/"plateau.ndjson"
        with proof.open("xb") as out:
            subprocess.run(["leanexport","CensusAudit","--",*NAMES],env=env,cwd=d,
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
