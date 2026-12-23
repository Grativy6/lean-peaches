"""Replay local audit modules with the joint pinned source resolver.

Adapted from Room A's check_joint.py and check_proof.py. The earlier
runners and their receipts remain unchanged. A declaration free of
axioms must have its own line in Lean's response as well.
"""
import argparse, json, os, re, shutil, subprocess, tempfile
from pathlib import Path
from check_joint import closure
from replay import HERE, ORIGINAL, RECEIPT, digest, require


def read_axioms(names, output):
    rows={}
    for line in output.splitlines():
        row=re.fullmatch(r"'([\w.]+)' depends on axioms: \[([^]]+)\]",line)
        bare=re.fullmatch(r"'([\w.]+)' does not depend on any axioms",line)
        require(row or bare,line)
        name=(row or bare)[1]
        require(name not in rows,"Repeated receipt for "+name)
        values=row[2].split(", ") if row else []
        require(set(values)<={"propext","Classical.choice","Quot.sound"},line)
        rows[name]=values
    require(list(rows)==names,"Incomplete or reordered inventory")
    return rows


def verify(main):
    paths=closure(main)
    historical={}
    for base in ("lean","origin","ParityAudit","ComplexAudit","UnboundedAudit"):
        saved=json.loads(RECEIPT.with_name(base+".json").read_bytes())
        for name,old in saved["sources"].items():
            require(historical.setdefault(name,old)==old, "Pin disagreement "+name)
    inputs={p.name:digest(p) for p in paths.values()}
    for name,now in inputs.items():
        require(now==historical.get(name,now), "Changed source "+name)
    names=re.findall(r"^#print axioms ([\w.]+)$",paths[main].read_text(),flags=re.M)
    require(names and len(set(names))==len(names), "Bad inventory")
    print(main,len(paths),"modules",len(names),"targets",flush=True)
    with tempfile.TemporaryDirectory(prefix="joint-proof-") as temp:
        d=Path(temp)
        env=dict(os.environ,LEAN_PATH=temp+os.pathsep+os.environ["LEAN_PATH"])
        shutil.copyfile(ORIGINAL/"lean-toolchain",d/"lean-toolchain")
        def run(*args):
            p=subprocess.run(args,cwd=d,env=env,timeout=1800,text=True,
                             stdin=subprocess.DEVNULL,capture_output=True)
            require(not p.returncode and not p.stderr and "sorryAx" not in p.stdout,
                    (args[:3],p.returncode,p.stdout[-2000:],p.stderr[-1600:]))
            return p.stdout
        version=run("lean","--version").strip()
        require(version==saved["lean"],"Lean version differs")
        for mod,p in paths.items():
            shutil.copyfile(p,d/p.name)
            require(digest(d/p.name)==inputs[p.name],p.name+" copy mismatch")
            flags=["-DautoImplicit=false"] if p.parent==HERE else []
            out=run("lean","-j2","-DwarningAsError=true",*flags,"-o",mod+".olean",p.name)
            if mod in ("PhaseCount","Deadline","CountBoth","AlwaysSimple",main):
                print("Compiled",mod,flush=True)
        axioms=read_axioms(names,out)
        proof=d/"phase.ndjson"
        with proof.open("xb") as out:
            subprocess.run(["leanexport",main,"--",*names],cwd=d,env=env,timeout=900,
                           stdin=subprocess.DEVNULL,check=True,stdout=out)
        before=digest(proof)
        print("Export",proof.stat().st_size,before,flush=True)
        first=run("leanchecker","--from-export",proof.name).strip()
        require("Lean default kernel accepts" in first,first)
        print(first,flush=True)
        second=run("lean4lean","-v","--import",proof.name).splitlines()
        loaded={z.split("adding thmDecl ",1)[1].split()[0] for z in second if "adding thmDecl " in z}
        require(set(names)<=loaded and second[-1].startswith("checked "),"Second reader")
        require(before==digest(proof),"Export changed")
        print(second[-1],flush=True)
        return dict(module=main,lean=version,sources=inputs,axioms=axioms,targets=names,
                    pins={study:digest(HERE.parent/study/"pins.json") for study in
                          ("claim-window-roots","claim-window-settling")},
                    runners={p:digest(HERE/p) for p in ("replay.py","check_joint.py","check_combined.py")},
                    export=before,export_bytes=proof.stat().st_size,readers=[first,second[-1]])


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("module")
    cli.add_argument("--record",action="store_true")
    args=cli.parse_args()
    require(re.fullmatch(r"\w+Audit",args.module),"Supply a local audit module")
    save=RECEIPT.with_name(args.module+".json")
    require(not args.record or not save.exists(),"Receipt exists")
    report=verify(args.module)
    if args.record:
        with save.open("x") as out:
            out.write(json.dumps(report,indent=2)+"\n")
    elif save.is_file():
        old=json.loads(save.read_bytes())
        changes=[k for k in report if report[k]!=old.get(k)]
        require(set(changes)<={"export","export_bytes"},changes)
        print("Changed export bytes" if changes else "Exact receipt match")
