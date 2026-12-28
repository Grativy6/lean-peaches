"""Replay this basket at the original Lean and every original Lake revision."""
from hashlib import sha256
import json, os, subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
OLD = Path(os.environ.get("GEN1_LEAN_433", Path.home()/".cache/hearthline-rh-20261127-3s9rdtk0/elan/toolchains/leanprover--lean4---v4.33.1/bin/lean"))
LIB = Path(os.environ.get("GEN1_PACKAGES_433",Path.home()/"work/lean-collatz-bench/repo/.lake/packages"))


def replay():
    pins = json.loads((HERE/"pins.json").read_bytes())
    for name,info in pins.items():
        if sha256((HERE/name).read_bytes()).hexdigest() != info["sha256"]:
            raise ValueError(name)
    revs = json.loads((HERE/"lean/original-manifest.json").read_bytes())["packages"]
    if (HERE/"lean/original-toolchain").read_text().strip()!="leanprover/lean4:v4.33.1":
        raise ValueError("Wrong toolchain pin")
    search = []
    for p in revs:
        lib = LIB/p["name"]
        found = subprocess.check_output(["git","-C",lib,"rev-parse","HEAD"],text=True,
                        env=dict(os.environ,GIT_OPTIONAL_LOCKS="0",GIT_NO_LAZY_FETCH="1")).strip()
        if found != p["rev"]:
            raise ValueError((lib,found,p["rev"]))
        search.append(str(lib/".lake/build/lib/lean"))
    print("All",len(revs),"original package HEADs matched.")
    with TemporaryDirectory() as tmp:
        env = dict(os.environ,PATH=str(OLD.parent)+os.pathsep+os.environ["PATH"],
                   LEAN_SYSROOT=str(OLD.parent.parent),LEAN_PATH=os.pathsep.join([tmp]+search))
        def call(*args):
            p=subprocess.run([str(OLD),*args],env=env,cwd=tmp,stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,timeout=150,text=True)
            if p.returncode or "sorryAx" in p.stdout or "warning:" in p.stdout:
                raise RuntimeError(p.stdout[-1200:])
            return p.stdout
        version=call("--version")
        if "version 4.33.1," not in version:
            raise ValueError(version)
        print(version.strip())
        for module in ("Swirl","Motion","Budget","Transport","Collapse","Passage","TwoScales"):
            src = HERE/"lean"
            if module!="TwoScales": src=src/"pinned"
            name=module+".lean"
            (Path(tmp)/name).write_bytes((src/name).read_bytes())
            call("-j2","-s65536","-DwarningAsError=true","-o",module+".olean",name)
        report=call("-j2","-s65536","-DwarningAsError=true","--run",str(HERE/"lean/original-check/Audit.lean"))
        roots=("RingLab.fixed_circle","RingLab.total_passage","TwoScales.fixed_law","TwoScales.integral_law",
               "TwoScales.scale_law","TwoScales.zoom_law","TwoScales.escape_law")
        for name in roots:
            if "PASS "+name+" " not in report: raise ValueError(name)
        for line in report.splitlines():
            if not line.startswith("PASS ") or line.split()[1] in roots: print(line)
        print("PASS original modules and bridge, including declaration replay.")


if __name__=="__main__":
    replay()
