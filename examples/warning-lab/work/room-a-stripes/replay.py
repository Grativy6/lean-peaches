"""Rebuild the stripe theorems with the existing Claim Window environment.
Use --record once to save a new receipt. No parameters means read-only replay.
"""
import ast, json, hashlib, re, shutil, subprocess, sys, os
from pathlib import Path

def digest(p): return hashlib.sha256(p.read_bytes()).hexdigest()

def ancestor_files(b):
    ast_tree=ast.parse((b/'check.py').read_bytes())
    prior=next(ast.literal_eval(stmt.value) for stmt in ast_tree.body if isinstance(stmt,ast.Assign) and getattr(stmt.targets[0],"id",None)=="PRIOR")
    pins=json.loads((b/'pins.json').read_bytes())
    sources={}
    def visit(m):
        if m in sources or m.startswith("Mathlib"): return
        name=m+".lean"
        src=b/name
        if m in prior:
            local=b/"prior"/name
            src=local if local.is_file() else b.parent/prior[m]
        if digest(src)!=pins[name]: raise ValueError(f"Changed dependency {name}")
        for dep in re.findall(r"^import\s+([\w.]+)",src.read_text(),flags=re.M): visit(dep)
        sources[m]=src
    visit("Arrival")
    return sources

import tempfile

HERE = Path(__file__).resolve().parent
ORIGINAL = HERE.parent / "claim-window-roots"
RECEIPT = HERE.parents[1] / "receipt-archives/2026-12-22-room-a-stripes/lean.json"
OWN = """FourCoefficients Prefix CertifiedDigits Degree Split DiskCapacity
Propagation FourMissing StripeInterpolation StripeCongruence StripeRule StripeTable
StripeRoots StripeAudit""".split()
TARGETS = ["Stripes." + name for name in """census_eq four_missing four_missing_class table_bound outside all_valid class_split segment_change weight_change split count_bound gap_step persists interpolate""".split()]

def require(ok, why):
    if not ok:
        raise RuntimeError(why)

def replay():
    ancestors = ancestor_files(ORIGINAL)
    require(not set(ancestors).intersection(OWN), "module collision")
    files = {**ancestors, **{m: HERE/f"{m}.lean" for m in OWN}}
    hashes = {m+".lean":digest(p) for m,p in files.items()}
    require("LEAN_PATH" in os.environ, "Source work/claim-window-meaning/environment.sh")
    with tempfile.TemporaryDirectory(prefix="stripe-proof-") as tmp:
        d = Path(tmp)
        env = dict(os.environ, LEAN_PATH=tmp + os.pathsep + os.environ["LEAN_PATH"])
        shutil.copyfile(ORIGINAL/"lean-toolchain", d/"lean-toolchain")
        def run(*args):
            p = subprocess.run(args, cwd=d, env=env, capture_output=True,
                               stdin=subprocess.DEVNULL, timeout=1800, text=True)
            require(p.returncode == 0 and not p.stderr and "sorryAx" not in p.stdout,
                    (args[:3], p.returncode, p.stderr[-1600:], p.stdout[-1600:]))
            return p.stdout
        version = run("lean","--version").strip()
        require("version 4.37.0-rc1," in version, version)
        print(version, "rebuilding", len(ancestors), "original modules and", len(OWN), "local modules", flush=True)
        for mod,path in files.items():
            name = mod+".lean"
            shutil.copyfile(path,d/name)
            require(digest(d/name) == hashes[name], name)
            opts = ["-DautoImplicit=false"] if mod in OWN else []
            report = run("lean","-j2","-DwarningAsError=true",*opts,"-o",mod+".olean",name)
            if mod in ("Arrival","StripeRoots"):
                print("Compiled", mod, flush=True)
        axioms = {}
        for line in report.splitlines():
            match = re.fullmatch(r"'(Stripes\.\w+)' depends on axioms: \[(.*)\]", line)
            require(match is not None,line)
            ax = match[2].split(", ")
            require(set(ax) <= {"propext","Classical.choice","Quot.sound"},line)
            axioms[match[1]] = ax
        require(list(axioms) == TARGETS, "Missing axiom report")
        proof = d/"stripe.ndjson"
        with proof.open("xb") as out:
            subprocess.run(["leanexport","StripeAudit","--",*TARGETS], env=env, cwd=d,
                           stdout=out, check=True, stdin=subprocess.DEVNULL, timeout=900)
        before = digest(proof)
        print("Export",proof.stat().st_size,before,flush=True)
        first = run("leanchecker","--from-export",proof.name).strip()
        require("Lean default kernel accepts" in first,first)
        print(first,flush=True)
        lines = run("lean4lean","-v","--import",proof.name).splitlines()
        loaded = {s.split("adding thmDecl ",1)[1].split()[0] for s in lines if "adding thmDecl " in s}
        require(set(TARGETS) <= loaded and lines[-1].startswith("checked "), "Incomplete second replay")
        require(digest(proof)==before,"Export changed")
        print(lines[-1],flush=True)
        return dict(sources=hashes, original_pins=digest(ORIGINAL/"pins.json"),
                    runner=digest(Path(__file__)), lean=version, targets=TARGETS, axioms=axioms,
                    export=before, export_bytes=proof.stat().st_size, readers=[first,lines[-1]])

if __name__ == "__main__":
    require(sys.argv[1:] in ([],["--record"]), "usage: python3 replay.py [--record]")
    save = bool(sys.argv[1:])
    require(not save or not RECEIPT.exists(),"Receipt exists")
    result = replay()
    if save:
        with RECEIPT.open("x") as out:
            out.write(json.dumps(result,indent=2)+"\n")
    elif RECEIPT.is_file():
        old = json.loads(RECEIPT.read_bytes())
        different = [k for k in result if result[k]!=old.get(k)]
        require(set(different)<={"export","export_bytes"}, different)
        print("Changed export bytes" if different else "Exact receipt match")
