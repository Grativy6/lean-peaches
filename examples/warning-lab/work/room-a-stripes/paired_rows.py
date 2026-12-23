"""Bound orders for the small rows omitted by the gap estimate."""
from pathlib import Path
from tempfile import TemporaryDirectory
from hashlib import sha256
from math import comb
import json,subprocess,sys

HERE=Path(__file__).resolve()
ROOT=HERE.parents[2]/"receipt-archives/2026-12-22-room-a-stripes"
OUT=ROOT/"paired-rows.json"


def require(ok,msg):
    if not ok:
        raise ArithmeticError(msg)


def run():
    # Exact integer first row of the downward traversal.
    n=65535
    mask=(1<<64)-1
    total=0
    coeff=1
    row=[]
    for i in range(n//2):
        total+=coeff
        row.append(str(total&mask))
        coeff=coeff*(n-i)//(i+1)
    require(total+coeff==1<<(n-1),"odd middle")
    data=" ".join(row)+"\n"
    flags=["-std=c++20","-O3","-Wall","-Wextra","-Werror"]
    src=HERE.with_suffix(".cpp")
    with TemporaryDirectory(dir=ROOT,prefix="row-check-") as scratch:
        exe=str(Path(scratch)/"check")
        subprocess.run(["g++",*flags,str(src),"-o",exe],check=True,timeout=120)
        task=subprocess.run([exe],input=data,text=True,capture_output=True,timeout=180)
        require(task.returncode==0 and not task.stderr,(task.returncode,task.stderr))
    peak=0
    count=0
    samples=[]
    lines=task.stdout.splitlines()
    require(len(lines)==n-47,"short report")
    for i,line in enumerate(lines,48):
        num,v,b,h=map(int,line.split())
        require(num==i and 0<=b<i//2 and 0<=v<min(64,i-3*(i.bit_length()-1)),"coverage")
        count+=i//2
        if v>peak:
            peak=v
            samples.append([i,b,v])
        if i<=200:
            hashval=0
            for j in range(i//2):
                word=sum(comb(i,k) for k in range(j+1))
                hashval=(hashval*131+word)&mask
            require(hashval==h,"control")
    for a,b,v in samples:
        value=1
        c=1
        for j in range(1,b+1):
            c=c*(a+1-j)//j
            value+=c
        require(value%(1<<(v+1))==1<<v,"record order")
    return dict(scope="All A from 48 through 65535. All cutoffs before the center. The odd center is excluded. The opposite side follows by complement.",
        arithmetic="64-bit unsigned residues. A zero word is a failure. Exact last row and all record orders checked with Python integers.",
        first=48,last=n,count=count,rows=len(lines),records=samples,maximum=peak,
        flags=flags,compiler=subprocess.check_output(["g++","--version"],text=True).splitlines()[0],
        input_hash=sha256(data.encode()).hexdigest(),row_hash=sha256(task.stdout.encode()).hexdigest(),
        sha256={p.name:sha256(p.read_bytes()).hexdigest() for p in [HERE,src]})


if __name__=="__main__":
    result=run()
    if sys.argv[1:]==["--record"]:
        with OUT.open("x") as f:
            f.write(json.dumps(result,indent=2)+"\n")
    else:
        require(sys.argv[1:]==[] and result==json.loads(OUT.read_bytes()),"changed receipt")
    print(result["count"],"cutoffs, largest order",result["maximum"],"at",result["records"][-1])
