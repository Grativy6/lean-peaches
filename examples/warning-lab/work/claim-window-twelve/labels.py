"""Compile the pinned Lean sender. Check all 2^25 inputs against a running count."""
from pathlib import Path
import concurrent.futures,hashlib,json,os,shutil,subprocess,tempfile
import check

def labels():
    pins=json.loads((check.ROOT/"inputs.json").read_bytes())
    with tempfile.TemporaryDirectory(prefix="labels-twelve-") as t:
        d=Path(t)
        shutil.copyfile(check.ROOT/"lean-toolchain",d/"lean-toolchain")
        env=dict(os.environ,LEAN_PATH=t)
        files=[]
        for m in ["Capacity","KSwaps","Labels"]:
            name=m+".lean"
            shutil.copyfile(check.source(m),d/name)
            if m!="Labels" and pins[name]!=check.digest(d/name):raise RuntimeError(name)
            subprocess.run(["lean","-j2","-DwarningAsError=true","-o",m+".olean","-c",m+".c",name],
                            env=env,cwd=d,check=True,timeout=120)
            files.append(m+".c")
        subprocess.run(["leanc","-O3","-o","labels",*files],env=env,cwd=d,check=True,timeout=120)
        def part(start):
            return subprocess.check_output([str(d/"labels"),str(start),str(start+128)],env=env,cwd=d,timeout=300)
        rank=0
        limit=2**24
        digest=hashlib.sha256()
        with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
            for j,data in enumerate(pool.map(part,range(0,8192,128))):
                if j%8==0:print("Checking batch",128*j,flush=True)
                lines=data.splitlines()
                if len(lines)!=128:raise ValueError("Missing batches")
                for h,line in enumerate(lines):
                    values=list(map(int,line.split(b",")))
                    if len(values)!=4096:raise ValueError(h)
                    for i,x in enumerate(values):
                        mask=(j*128+h)*4096+i
                        over=mask.bit_count()>12
                        if x!=(limit if over else rank):raise ValueError(mask)
                        rank+=int(not over)
                digest.update(b"\n".join(lines)+b"\n")
        if rank!=limit:raise ValueError("Missing legal answers")
        print("PASS 33554432 labels. Legal rows",rank,"overflow",2*limit-rank)
        print("SHA256",digest.hexdigest())

if __name__=="__main__":labels()
