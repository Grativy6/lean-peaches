"""Rerun one or both executable comparisons separately from proof replay.
Usage python3 -B experiments.py --odd and/or --roots. GP is needed only for --roots.
"""
from pathlib import Path
import argparse,json,os,shutil,subprocess,sys,tempfile
import check

def run(odd,roots):
    R=check.ROOT
    files=json.loads((R/"sources.json").read_bytes())
    check.need(files==check.pins(),"Lean input mismatch")
    need={"FindAll"} if odd else set()
    if roots:need.add("Climb")
    for m in reversed(check.MODULES):
        if m in need:
            for line in check.source(m).read_text().splitlines():
                if line.startswith("import "):
                    for name in line.split()[1:]:
                        if name in check.MODULES:need.add(name)
    with tempfile.TemporaryDirectory(prefix="two-readers-") as tmp:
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
        if roots:
            subprocess.run([sys.executable,"-B","check_roots.py"],cwd=R,env=env,
                stdin=subprocess.DEVNULL,check=True,timeout=1200)
        if odd:
            rows=subprocess.check_output(["lean","-j1","--run","Explore.lean"],cwd=R,env=env,
                stdin=subprocess.DEVNULL,timeout=1800).decode("utf-8").splitlines()
            check.need(rows==(R/"exploration.txt").read_text().splitlines(),"odd result differs")
            print("PASS",len(rows),"Lean executable rows")

if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--odd",action="store_true")
    cli.add_argument("--roots",action="store_true")
    args=cli.parse_args()
    if not args.odd and not args.roots:cli.error("Choose --odd, --roots, or both.")
    run(args.odd,args.roots)
