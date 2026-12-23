"""Check all 360 positions bit for bit without saving giant integers."""
from pathlib import Path
from math import comb
from hashlib import sha256
import subprocess,sys,os

def need(x,note):
    if not x:raise ValueError(note)

def lines(cmd):
    proc=subprocess.run(cmd,check=True,capture_output=True,timeout=900,stdin=subprocess.DEVNULL)
    need(not proc.stderr,proc.stderr[:500])
    return proc.stdout.splitlines()

def check():
    gp={}
    for line in lines([os.environ.get("GP","gp"),"-fq","-s","160M","roots20.gp"]):
        r,a,n=line.split()
        gp[int(r),int(a)]=int(n,16)
    need(len(gp)==20,len(gp))
    print("PASS derived 20 branches by counting a full period",flush=True)
    lean=lines(["lean","-j1","--run","Emit20.lean"])
    out=[]; seen=set();sieve=[]; code=sha256()
    for row in lean:
        r,a,v,j,data=row.split(maxsplit=4)
        r,a,v,j=map(int,[r,a,v,j])
        need((r,a) in gp and 2*a==v and 0<=j<18 and (r,a,j) not in seen,(r,a,j))
        seen.add((r,a,j))
        bits=2**(j+1)+2+a
        raw=b"".join(int(q).to_bytes(8,'little') for q in data.split())
        code.update(raw)
        x=int.from_bytes(raw,"little")
        need(x==gp[r,a]%(1<<bits),(r,a,j,"disagreement"))
        out.append((r,a,j,x.bit_length(),x%2**32,x%131071,x%127))
        if x>20 and x!=41 and sum(comb(x%131071,l) for l in range(21))%131071 in [1<<i for i in range(17)]:
            sieve.append((r,a,j,x))
    need(len(seen)==360,len(seen))
    for r,a,j,x in sieve:
        need(sum(comb(x%127,l) for l in range(21))%127 not in [1<<i for i in range(7)],(r,a,j))
    need(len(out)==360 and all(v[1]<=5 for v in out),"coverage")
    print("PASS all stages 0..17 across 20 branches. Word fingerprint",code.hexdigest())
    print("Remaining after 17-bit filter",[(r,a,j,x.bit_length()) for r,a,j,x in sieve])
    txt="".join(" ".join(map(str,line))+"\n" for line in out)
    p=Path("positions.txt")
    if "--save" in sys.argv:
        with p.open("x") as f:f.write(txt)
    need(txt==p.read_text(),"display mismatch")
    print("PASS all recorded display positions")

if __name__=="__main__":check()
