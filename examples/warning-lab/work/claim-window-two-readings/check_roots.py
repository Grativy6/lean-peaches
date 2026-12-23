"""Compare every bit of two constructions. The long values stay in RAM.
Use a built Climb.olean in LEAN_PATH. GP defaults to gp on PATH.
"""
import os,subprocess,hashlib
from pathlib import Path
from math import comb

def need(ok, message):
    if not ok:raise ValueError(message)

def rows(cmd):
    r=subprocess.run(cmd,capture_output=True,check=True,timeout=600)
    need(not r.stderr,r.stderr[:250])
    result={}
    for line in r.stdout.splitlines():
        j,i,n=line.split(b' ',2)
        key=int(j),int(i)
        need(key not in result,key)
        result[key]=n
    need(set(result)=={(j,i) for j in [10,13,16,19] for i in range(16)},"inventory")
    return result

if __name__=="__main__":
    gp=rows([os.environ.get("GP","gp"),"-fq","-s","128M","roots.gp"])
    lean=rows(["lean","-j1","--run","Emit.lean"])
    for j in (10,13,16,19):
        bits=2**(j+1)+2
        fingerprint=hashlib.sha256()
        positions=[]
        for i in range(16):
            x=int(gp[j,i],16)
            v=lean[j,i].split()
            need(len(v)==(bits+63)//64,"word count")
            raw=b"".join(int(m).to_bytes(8,"little") for m in v)
            need(int.from_bytes(raw,"little")==x,(i,j))
            need(x%16==i and x<1<<bits,"position")
            fingerprint.update(raw)
            positions.append(x)
        if j==19:
            brief=Path(__file__).with_name("positions.txt").read_text().splitlines()
            need(len(brief)==16,"branch count")
            for i,x in enumerate(positions):
                need([int(c) for c in brief[i].split()]==[i,x.bit_length()-1,x%131071,x%127],"reduced table")
            survivor=positions[13]+(585<<1048578)
            for p,z in [(131071,2048),(127,17)]:
                need(sum(comb(survivor%p,k) for k in range(17))%p==z,p)
            print("PASS all short residues and the two readings of the first survivor")
        r=min(positions)
        print("PASS stage",j,"all 16 branches at",bits,"input digits, first at",
              positions.index(r),"floor log2",r.bit_length()-1,"word hash",fingerprint.hexdigest())
