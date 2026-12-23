"""Build the dependencies of EmitRuns, then compare sixteen full prefixes with PARI/GP."""
from pathlib import Path
import json,os,shutil,subprocess,sys,tempfile
import check

def run():
    R=check.ROOT
    files=json.loads((R/"pins.json").read_bytes())
    check.need(files==check.pins(),"Lean input mismatch")
    need={"Climb"}
    for m in reversed(check.MODULES):
        if m in need:
            for line in check.source(m).read_text().splitlines():
                if line.startswith("import "):
                    for name in line.split()[1:]:
                        if name in check.MODULES:need.add(name)
    with tempfile.TemporaryDirectory(prefix="long-runs-") as tmp:
        d=Path(tmp)
        env=dict(os.environ,LEAN_PATH=os.pathsep.join([tmp]+[str(Path(p).resolve())
            for p in os.environ.get("LEAN_PATH","").split(os.pathsep) if p]))
        for m in check.MODULES:
            if m not in need:continue
            file=m+".lean"
            shutil.copyfile(check.source(m),d/file)
            check.need(check.digest(d/file)==files[file],m)
            subprocess.run(["lean","-j1","-DwarningAsError=true","-o",m+".olean",file],env=env,
                cwd=d,stdin=subprocess.DEVNULL,stdout=subprocess.DEVNULL,check=True,timeout=1200)
        subprocess.run([sys.executable,"-B","compare.py"],cwd=R,env=env,
                       stdin=subprocess.DEVNULL,check=True,timeout=1200)

if __name__=="__main__":run()
