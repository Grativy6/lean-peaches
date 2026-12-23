"""Fresh local replay of an audit module and its actual imports.

Example: python3 -B check_proof.py LiftAudit
An optional --record creates a new file under the Room A receipt directory.
This reuses the original workshop source resolver and its SHA-256 checks.
"""
from replay import HERE, ORIGINAL, RECEIPT, ancestor_files, digest, require
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import json
import os
import re
import shutil
import subprocess


def closure(module):
    pinned = ancestor_files(ORIGINAL)
    files = {}
    prior = json.loads(RECEIPT.read_bytes())["sources"]
    def visit(name):
        if name in files or name.startswith("Mathlib."):
            return
        require(re.fullmatch(r"\w+",name) is not None, name)
        p = pinned.get(name, HERE/(name+".lean"))
        if p.name in prior:
            require(digest(p)==prior[p.name],name+" changed")
        for dep in re.findall(r"^import\s+([\w.]+)", p.read_text(),flags=re.M):
            visit(dep)
        files[name] = p
    visit(module)
    return files


def verify(module, d):
    require("LEAN_PATH" in os.environ,"Source work/claim-window-meaning/environment.sh")
    files = closure(module)
    hashes = {src.name:digest(src) for src in files.values()}
    names = re.findall(r"^#print axioms ([\w.]+)$",files[module].read_text(),flags=re.M)
    require(names and len(names)==len(set(names)), "Check target inventory")
    env = dict(os.environ, LEAN_PATH=str(d)+os.pathsep+os.environ["LEAN_PATH"])
    shutil.copyfile(ORIGINAL/"lean-toolchain",d/"lean-toolchain")

    def run(*args):
        p = subprocess.run(args,env=env,cwd=d,stdin=subprocess.DEVNULL,
                           timeout=1800,text=True,capture_output=True)
        require(p.returncode==0 and not p.stderr and "sorryAx" not in p.stdout,
                (args[:3],p.returncode,p.stdout[-1200:],p.stderr[-1200:]))
        return p.stdout

    version = run("lean","--version").strip()
    require(version==json.loads(RECEIPT.read_bytes())["lean"],"Lean version changed")
    print(module,len(files),"modules",len(names),"targets",flush=True)
    for m,src in files.items():
        shutil.copyfile(src,d/src.name)
        require(digest(d/src.name)==hashes[src.name], "Copy changed")
        flags = ["-DautoImplicit=false"] if src.parent==HERE else []
        report = run("lean","-j2","-DwarningAsError=true",*flags,"-o",m+".olean",src.name)
    audits = {}
    for line in report.splitlines():
        match = re.fullmatch(r"'([\w.]+)' depends on axioms: \[(.*)\]",line)
        bare = re.fullmatch(r"'([\w.]+)' does not depend on any axioms",line)
        if bare:
            audits[bare[1]] = []
        else:
            require(match is not None,line)
            audits[match[1]] = match[2].split(", ")
            require(set(audits[match[1]])<={"propext","Classical.choice","Quot.sound"},line)
    require(list(audits)==names, "Incomplete target audit")
    proof = d/"proof.ndjson"
    with proof.open("xb") as out:
        subprocess.run(["leanexport",module,"--",*names],env=env,cwd=d,
                       stdin=subprocess.DEVNULL,timeout=900,check=True,stdout=out)
    before = digest(proof)
    print("Export",proof.stat().st_size,before,flush=True)
    one = run("leanchecker","--from-export",proof.name).strip()
    require("Lean default kernel accepts" in one,one)
    print(one,flush=True)
    lines = run("lean4lean","-v","--import",proof.name).splitlines()
    loaded = {s.split("adding thmDecl ",1)[1].split()[0] for s in lines if "adding thmDecl " in s}
    require(set(names)<=loaded and lines[-1].startswith("checked "),"Incomplete second replay")
    require(before==digest(proof),"Proof changed during replay")
    print(lines[-1],flush=True)
    return dict(module=module,lean=version,base_receipt=digest(RECEIPT),
                runners={p:digest(HERE/p) for p in ("replay.py","check_proof.py")},
                sources=hashes,axioms=audits,export=before,export_bytes=proof.stat().st_size,
                readers=[one,lines[-1]])


if __name__=="__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("module")
    cli.add_argument("--record",action="store_true")
    args = cli.parse_args()
    require(re.fullmatch(r"\w+Audit",args.module),"Supply the local audit module")
    receipt = RECEIPT.with_name(args.module+".json")
    require(not args.record or not receipt.exists(), "Receipt exists")
    with TemporaryDirectory(prefix="stripe-proof-") as tmp:
        report = verify(args.module,Path(tmp))
    if args.record:
        with receipt.open("x") as f:
            f.write(json.dumps(report,indent=2)+"\n")
    elif receipt.exists():
        old = json.loads(receipt.read_bytes())
        changes = [k for k in report if report[k]!=old.get(k)]
        require(set(changes)<={"export","export_bytes"},changes)
        print("Changed export bytes" if changes else "Exact receipt match")
