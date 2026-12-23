"""Reproduce the 8,250 browser comparison labels with Lean."""
from pathlib import Path
import json,os,subprocess,sys,tempfile,shutil
import check
s=check.ROOT
with tempfile.TemporaryDirectory(prefix="labels-14-") as directory:
    dest=Path(directory)
    shutil.copyfile(s/"lean-toolchain",dest/"lean-toolchain")
    pins=json.loads((s/"inputs.json").read_bytes())
    for mod in ["Capacity","KSwaps","Labels14"]:
        f=mod+".lean"
        shutil.copyfile(check.source(mod),dest/f)
        if mod!="Labels14":check.need(check.digest(dest/f)==pins[f],f)
        p=subprocess.run(["lean","-j1","-DwarningAsError=true","-o",mod+".olean",f],
            cwd=dest,check=True,capture_output=True,timeout=300,env=dict(os.environ,LEAN_PATH=directory))
        check.need(not p.stderr,mod)
    rows=p.stdout.decode().splitlines()
    assert len(rows)==8250 and len(set(line.split()[0] for line in rows))==8250
    check.need(rows==(s/"labels.txt").read_text().splitlines(),"Label mismatch")
    print("PASS",len(rows),"distinct test inputs with the pinned Lean sender")
