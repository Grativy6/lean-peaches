"""Check the exact split and four escapes against the pinned base replay."""
from replay import (HERE, ORIGINAL, RECEIPT, OWN, ancestor_files, require, digest)
import json, os, re, shutil, subprocess, sys, tempfile
from pathlib import Path

EXTRA = "ExactSplit FirstStripe StripeOrigin BeyondTable OriginAudit".split()
NAMES = ["Stripes."+m for m in "linear_exact exact_loss trace_law first_tests first_cover first_trace cleared_loss first_loss first_iff deeper_checked beyond_table".split()]

def check(d):
    env = dict(os.environ, LEAN_PATH=str(d)+os.pathsep+os.environ["LEAN_PATH"])
    def run(*args):
        p = subprocess.run(args, env=env, cwd=d, stdin=subprocess.DEVNULL,
                           text=True, capture_output=True, timeout=1800)
        require(not p.returncode and not p.stderr and "sorryAx" not in p.stdout,
                (args[:3],p.returncode,p.stdout[-1200:],p.stderr[-1200:]))
        return p.stdout
    old = json.loads(RECEIPT.read_bytes())
    shutil.copyfile(ORIGINAL/"lean-toolchain", d/"lean-toolchain")
    version = run("lean","--version").strip()
    require(version==old["lean"], "Lean version changed")
    files = {**ancestor_files(ORIGINAL),**{m:HERE/(m+".lean") for m in OWN}}
    require({m+".lean":digest(p) for m,p in files.items()}==old["sources"],"Base changed")
    files.update({m:HERE/(m+".lean") for m in EXTRA})
    hashes = {}
    print("Compiling",len(files),"modules",flush=True)
    for m,src in files.items():
        name = m+".lean"
        shutil.copyfile(src,d/name)
        if m in EXTRA:
            hashes[name] = digest(d/name)
        else:
            require(digest(d/name)==old["sources"][name],"Copy changed")
        flags = ["-DautoImplicit=false"] if m in OWN or m in EXTRA else []
        report = run("lean","-j2","-DwarningAsError=true",*flags,"-o",m+".olean",name)
        if m in EXTRA:
            print("Compiled",m,flush=True)
    audits = {}
    for line in report.splitlines():
        match = re.fullmatch(r"'(Stripes\.\w+)' depends on axioms: \[(.*)\]",line)
        require(match is not None,line)
        audits[match[1]] = match[2].split(", ")
        require(set(audits[match[1]])<={"propext","Classical.choice","Quot.sound"},line)
    require(list(audits)==NAMES,"Missing axiom report")
    proof = d/"origin.ndjson"
    with proof.open("xb") as out:
        subprocess.run(["leanexport",EXTRA[-1],"--",*NAMES],cwd=d,env=env,check=True,
                       stdin=subprocess.DEVNULL,stdout=out,timeout=900)
    before = digest(proof)
    print("Export",proof.stat().st_size,before,flush=True)
    one = run("leanchecker","--from-export",proof.name).strip()
    require("Lean default kernel accepts" in one,one)
    print(one,flush=True)
    two = run("lean4lean","-v","--import",proof.name).splitlines()
    loaded = {s.split("adding thmDecl ",1)[1].split()[0] for s in two if "adding thmDecl " in s}
    require(set(NAMES)<=loaded and two[-1].startswith("checked "),"Second reader")
    require(digest(proof)==before,"Export changed")
    print(two[-1],flush=True)
    return dict(base_receipt=digest(RECEIPT),sources=hashes,lean=version,axioms=audits,
                runners={name:digest(HERE/name) for name in ("replay.py","origin.py")},
                export=before,export_bytes=proof.stat().st_size,readers=[one,two[-1]])

if __name__=="__main__":
    receipt = RECEIPT.with_name("origin.json")
    require(sys.argv[1:] in ([],["--record"]), "usage: python3 origin.py [--record]")
    require(not sys.argv[1:] or not receipt.exists(),"Receipt exists")
    with tempfile.TemporaryDirectory(prefix="stripe-origin-") as tmp:
        report = check(Path(tmp))
    if sys.argv[1:]:
        with receipt.open("x") as out:
            out.write(json.dumps(report,indent=2)+"\n")
    elif receipt.is_file():
        old = json.loads(receipt.read_bytes())
        diff = [k for k in report if report[k]!=old.get(k)]
        require(set(diff)<={"export","export_bytes"},diff)
        print("Changed export bytes" if diff else "Exact receipt match")
