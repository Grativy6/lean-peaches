"""Rebuild the 96-bit excerpts and check every field with Python integers."""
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
    with tempfile.TemporaryDirectory(prefix="turn-peek-") as tmp:
        here=Path(tmp)
        paths=[str(Path(p).resolve()) for p in os.getenv("LEAN_PATH","").split(os.pathsep) if p]
        env=dict(os.environ,LEAN_PATH=os.pathsep.join([tmp,*paths]))
        def lean(*args,out=None):
            subprocess.run(["lean","-j1","-DwarningAsError=true",*args],
                           cwd=here,env=env,timeout=1400,check=True,stdout=out)
        shutil.copyfile(root/"lean-toolchain",here/"lean-toolchain")
        for name in check.MODULES[:check.MODULES.index("EvenScreen")]:
            src=name+".lean"
            shutil.copyfile(check.source(name),here/src)
            lean("-o",name+".olean",src)
        print("Built the prefix reader from source",flush=True)
        name="Peek.lean"
        shutil.copyfile(root/name,here/name)
        log=here/"peek.txt"
        with log.open("xb") as file:lean("--run",name,out=file)
        subprocess.run([sys.executable,"-B",str(root/"arithmetic.py"),"--lean",str(log)],
                       cwd=here,check=True,timeout=350)
        print("PASS Lean excerpts match saved GMP samples",flush=True)

if __name__=="__main__":main()
