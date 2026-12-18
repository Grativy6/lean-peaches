"""Generate kernel-checkable slices of the residue search. The scheduling
heuristic affects only the sizes of the jobs. Each slice is proved in Lean."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from time import monotonic
import subprocess
import os
import sys

SOURCE=Path(__file__).resolve().parent

def jobs():
    # Extra splits only on the four relatively expensive widths.
    for w in [420,570,600,510]+[w for w in range(426,630,6) if w not in (510,570,600)]:
        group={420:14,570:14,600:30,510:42}.get(w,210)
        step={420:2,570:2,600:3,510:3,540:42,546:42,480:42}.get(w,210)
        for i in range(0,210,group):
            yield (w,i,min(group,210-i),step)

def joined(w,parts):
    first,pos,length=parts[0]
    for ref,start,n in parts[1:]:
        if start!=pos+length:
            raise ValueError("missing interval")
        first=f"(slice_join (w:={w}) (start:={pos}) (n:={length}) (m:={n}) {first} {ref})"
        length+=n
    return first

def gen(info):
    w,i,n,step=info
    mod=f"Block{w}At{i}"
    lines=["import ResidueMasks","namespace MoreRoom","set_option maxRecDepth 8192",
           "set_option maxHeartbeats 4000000"]
    parts=[]
    for start in range(i,i+n,step):
        key=f"sub{w}at{start}"
        length=min(step,i+n-start)
        lines.append(f"private theorem {key} : checkSlice {w} {start} {length} = true := by decide +kernel")
        parts.append((key,start,length))
    lines.append(f"theorem {mod} : checkSlice {w} {i} {n} = true :=\n  "+joined(w,parts))
    lines.append("end MoreRoom")
    return mod,"\n".join(lines)+"\n"

def generate(root):
    tasks=list(jobs())
    imports=[]
    blocks={}
    for job in tasks:
        w,i,n,_=job
        name,text=gen(job)
        imports.append("import "+name)
        blocks.setdefault(w,[]).append((name,i,n))
        file=root/(name+".lean")
        if file.exists() and file.read_text()!=text: raise ValueError("Stale file")
        file.write_text(text)
    result=imports+["namespace MoreRoom","set_option maxRecDepth 8192",
      "set_option maxHeartbeats 4000000",
      "theorem all_widths {w : Nat} (lo : 420 ≤ w) (hi : w < 630) (mult : w % 6 = 0) :",
      "    checkSlice w 0 210 = true := by"]
    for w,ps in sorted(blocks.items()):
        result.extend([f"  by_cases eq{w} : w = {w}",f"  · subst w; exact {joined(w,ps)}"])
    result.extend(["  omega","end MoreRoom","#print axioms MoreRoom.all_widths"])
    (root/"AllWidths.lean").write_text("\n".join(result)+"\n")
    return tasks

def build(root,jobs_count=2,resume=False):
    tasks=generate(root)
    env=dict(os.environ,LEAN_PATH=str(root))
    begin=monotonic()
    def compile1(name):
        file=root/(name+".olean")
        if resume and file.is_file() and file.stat().st_size>0: return
        r=subprocess.run(["lean","-j1","-DwarningAsError=true","-o",file,name+".lean"],
                         cwd=root,env=env,capture_output=True,text=True)
        if r.returncode: raise RuntimeError(name+" "+str(r.returncode)+" "+(r.stdout+r.stderr)[:600])
        if "sorryAx" in r.stdout: raise ValueError(r.stdout)
        if r.stdout: print(r.stdout.strip(),flush=True)
        print(name,round(monotonic()-begin,1),flush=True)
    with ThreadPoolExecutor(max_workers=jobs_count) as pool:
        list(pool.map(compile1,[gen(t)[0] for t in tasks]))
    compile1("AllWidths")

if __name__=="__main__":
    build(Path(sys.argv[1]).resolve(),int(sys.argv[2]))
