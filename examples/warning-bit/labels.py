"""Compare all ten halfway experiments to the Lean program, with no Mathlib."""
import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def controls():
    pins = json.loads((ROOT/"inputs.json").read_bytes())
    out = []
    with tempfile.TemporaryDirectory(prefix="warning-labels-") as tmp:
        d = Path(tmp)
        shutil.copyfile(ROOT/"lean-toolchain",d/"lean-toolchain")
        for mod in ["Capacity", "KSwaps", "Labels"]:
            path = ROOT/"core"/(mod+".lean")
            if mod != "Labels" and hashlib.sha256(path.read_bytes()).hexdigest() != pins["core/"+path.name]:
                raise ValueError(path)
            shutil.copyfile(path, d/path.name)
            run = subprocess.run(["lean","-j2","-DwarningAsError=true","-o",mod+".olean",path.name],
                                          cwd=d, env=dict(os.environ,LEAN_PATH=tmp), timeout=360, stdout=subprocess.PIPE)
            if run.returncode:
                raise RuntimeError(run.stdout.decode("utf8")[-1400:])
            raw = run.stdout
    lines = raw.splitlines()
    if len(lines) != 10:
        raise ValueError("Expected ten rows")
    for k,line in enumerate(lines):
        heading,*values = map(int,line.split(b","))
        n, bound = 2*k+1, 4**k
        if heading != k or len(values)!=2*bound:
            raise ValueError(k)
        expected = 0
        for mask,value in enumerate(values):
            overflow = mask.bit_count()>k
            if value != (bound if overflow else expected):
                raise ValueError((k,mask,value,expected))
            expected += int(not overflow)
        if expected != bound:
            raise ValueError(("Count",k))
        digest = hashlib.sha256(line.split(b",",1)[1]+b"\n").hexdigest()
        out.append(dict(k=k,n=n,labels=len(values),sha256=digest))
        print("PASS",k,n,len(values),digest)
    return out


if __name__=="__main__":
    records = controls()
    table=ROOT/"labels.json"
    if "--record" in sys.argv:
        with table.open("x",encoding="utf8") as f:
            print(json.dumps(records,indent=2),file=f)
    if records != json.loads(table.read_bytes()):
        raise ValueError("Label fingerprints changed")
    print("PASS",sum(r["labels"] for r in records),"messages")
