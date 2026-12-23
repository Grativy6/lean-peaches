"""Cross-check the complex proof with the two frozen Claim Window studies.
Both studies supply modules beyond the old Arrival import closure.
Usage: python3 -B check_joint.py PhaseAudit
"""
import ast,os,re,subprocess,json,shutil,tempfile,argparse
from pathlib import Path
from replay import HERE, ORIGINAL, RECEIPT, digest, require

def closure(main):
    script=ast.parse((ORIGINAL/"check.py").read_bytes())
    prior=next(ast.literal_eval(s.value) for s in script.body if isinstance(s,ast.Assign) and
               getattr(s.targets[0],"id",None)=="PRIOR")
    pins=json.loads((ORIGINAL/"pins.json").read_bytes())
    series=ORIGINAL.parent/"claim-window-settling"
    other=json.loads((series/"pins.json").read_bytes())
    for n in set(pins)&set(other):
        require(pins[n]==other[n], ("Conflicting workshop sources",n))
    paths={}
    def visit(m):
        if m in paths or m.startswith("Mathlib."): return
        require(re.fullmatch(r"\w+",m) is not None, m)
        name=m+".lean"
        if name in pins:
            f=ORIGINAL.parent/prior[m] if m in prior else ORIGINAL/name
            require(digest(f)==pins[name],name+" changed in root study")
        elif name in other:
            f=series/name
            require(digest(f)==other[name],name+" changed in settling study")
        else:
            f=HERE/name
        for dep in re.findall(r"^import\s+([\w.]+)", f.read_text(),flags=re.M):
            visit(dep)
        paths[m]=f
    visit(main)
    return paths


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
    with tempfile.TemporaryDirectory(prefix="phase-proof-") as temp:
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
        axioms={}
        for line in out.splitlines():
            row=re.fullmatch(r"'([\w.]+)' depends on axioms: \[(.*)\]",line)
            require(row is not None,line)
            axioms[row[1]]=row[2].split(", ")
            require(set(axioms[row[1]])<={"propext","Classical.choice","Quot.sound"},line)
        require(list(axioms)==names,"Incomplete inventory")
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
                    runners={p:digest(HERE/p) for p in ("replay.py","check_joint.py")},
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
