"""Rebuild both Lean transcripts and check every field with Python integers."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import check

def main():
    root=check.ROOT
    if check.pins()!=json.loads((root/"full-pins.json").read_bytes()):
        raise ValueError("Source mismatch")
    with tempfile.TemporaryDirectory(prefix="narrow-stream-") as tmp:
        here=Path(tmp)
        paths=[str(Path(p).resolve()) for p in os.getenv("LEAN_PATH","").split(os.pathsep) if p]
        env=dict(os.environ,LEAN_PATH=os.pathsep.join([tmp,*paths]))
        def lean(*args,out=None):
            subprocess.run(["lean","-j1","-DwarningAsError=true",*args],
                           cwd=here,env=env,timeout=1400,check=True,stdout=out)
        shutil.copyfile(root/"lean-toolchain",here/"lean-toolchain")
        for name in check.MODULES:
            if name in ("NarrowAudit","FullAudit"):continue
            src=name+".lean"
            shutil.copyfile(check.source(name),here/src)
            lean("-o",name+".olean",src)
        print("Built both readers from source",flush=True)
        for name,compare in [("EmitRuns.lean","arithmetic.py"),("EmitClosed.lean","compare.py")]:
            shutil.copyfile(root/name,here/name)
            log=here/(name+".txt")
            with log.open("xb") as file:lean("--run",name,out=file)
            subprocess.run([sys.executable,"-B",str(root/compare),"--lean",str(log)],
                           cwd=here,check=True,timeout=350)
        print("PASS both Lean programs matched every independently reconstructed field",flush=True)

if __name__=="__main__":main()
