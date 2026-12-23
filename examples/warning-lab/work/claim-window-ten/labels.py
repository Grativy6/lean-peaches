"""Compare the Lean sender against independent enumeration for n=21."""
import hashlib,json,os,shutil,subprocess,sys,tempfile
from pathlib import Path
import check

def labels():
    pins=json.loads((check.ROOT/"inputs.json").read_bytes())
    with tempfile.TemporaryDirectory(prefix="labels-ten-") as t:
        d=Path(t)
        shutil.copyfile(check.ROOT/"lean-toolchain",d/"lean-toolchain")
        for m in ["Capacity","KSwaps","Labels"]:
            name=m+".lean"
            shutil.copyfile(check.source(m),d/name)
            if m!="Labels" and pins[name]!=check.digest(d/name):raise RuntimeError(name)
            p=subprocess.run(["lean","-j2","-DwarningAsError=true","-o",m+".olean",name],
                             env=dict(os.environ,LEAN_PATH=t),cwd=d,capture_output=True,timeout=900)
            if p.returncode or p.stderr:raise RuntimeError((p.stdout[-900:],p.stderr[-800:]))
        lines=p.stdout.splitlines()
        if len(lines)!=512:raise ValueError("Missing batches")
        limit=2**20
        rank=0
        for j,chunk in enumerate(lines):
            values=list(map(int,chunk.split(b",")))
            if len(values)!=4096:raise ValueError(j)
            for i,x in enumerate(values):
                mask=j*4096+i
                over=mask.bit_count()>10
                if x!=(limit if over else rank):raise ValueError(mask)
                rank+=int(not over)
        if rank!=limit:raise ValueError("Missing legal answers")
        data=b"\n".join(lines)+b"\n"
        h=hashlib.sha256(data).hexdigest()
        print("PASS 2097152 labels. Legal rows",rank,"overflow",2*limit-rank)
        print("SHA256",h)
        if len(sys.argv)==2:
            with open(sys.argv[1],"xb") as out:out.write(data)
if __name__=="__main__":labels()
