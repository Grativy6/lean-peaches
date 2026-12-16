"""Replay the source and withdrawal proofs against the published remainder reader."""
import argparse
from hashlib import sha256
import json, os, re, subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

PIN = "8aa79c93d7b80236389bc8ce8b17e5c02201f71c"
LOCAL = Path(__file__).resolve().parent
PUBLIC = ["CleanPeaches.Translation.Residue","Originals","Loss","Classes","Sources"]
DESK_A = {
    "Routes": "ea103267dc872d63c9c1b3a09b586634c2170effccbf6aa1d3332a3fab1c9e04",
    "Cards": "86441decf12d7f8b2e8543f3815588945a97605193fe65c5850090c6106185a9",
    "Six": "d5031ea95652086744f118c8899cf27ee2235812d6b9cd416acb5eacdf072da6",
    "Census": "2fec32dc6e3c36974620beefba6c6f95cb5308785af75a1bd0cd3edfb741000d",
    "Choices": "ab6d79717d99f611003a79ff4d6b6d11d7adaf6db6e61b1a5540d389ced34280",
    "Assign": "20d8c7a87fd8b2de3881fe0d5150eb208e06ccdf9a0bbd72c9fe9aa6a057d213"
}


def require(ok,details):
    if not ok:
        raise RuntimeError(details)


def replay(repo,temp):
    packages = [str(Path(p).resolve()) for p in os.environ["LEAN_PATH"].split(os.pathsep) if p]
    env = dict(os.environ,LEAN_PATH=os.pathsep.join([str(temp),*packages]),
               LEAN_NUM_THREADS="1",GIT_OPTIONAL_LOCKS="0",GIT_NO_LAZY_FETCH="1")
    def run(*args):
        p = subprocess.run(args,env=env,cwd=temp,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=240)
        require(p.returncode==0 and b"sorryAx" not in p.stdout,p.stdout.decode()[-1250:])
        return p.stdout

    def read(path):
        return run("git","--no-optional-locks","-C",repo,"show",PIN+":"+path)

    env["ELAN_TOOLCHAIN"] = read("lean-toolchain").decode().strip()
    version = run("lean","--version").decode().strip()
    require("version 4.37.0-rc1" in version,version)
    pin = next(p["rev"] for p in json.loads(read("lake-manifest.json"))["packages"] if p["name"]=="mathlib")
    print(version,"\nPinned source",PIN,"requires Mathlib",pin)
    modules = [*PUBLIC,*DESK_A]
    for m in modules:
        path=m.replace(".","/")+".lean"
        if m in PUBLIC:
            raw=read(("" if m.startswith("CleanPeaches.") else "examples/remainders/")+path)
        else:
            raw=(LOCAL/path).read_bytes().replace(b"\r\n",b"\n")
            require(sha256(raw).hexdigest()==DESK_A[m],m+" changed")
        file=temp/path
        file.parent.mkdir(parents=True,exist_ok=True)
        file.write_bytes(raw)
        trace = run("lean","-j1","-DautoImplicit=false","-DwarningAsError=true","-DmaxHeartbeats=4000000",
                    "--root="+str(temp),"-o",file.with_suffix(".olean"),file).decode()
        print(m,sha256(raw).hexdigest(),flush=True)
        if m in DESK_A:
            want = set(re.findall(r"^#print axioms (\w+)",raw.decode(),re.M))
            found = re.findall(r"'PrimeWorkshop\.(?:Routes|Cards|Census|Choices)\.(\w+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",trace)
            require(bool(want) and want=={k for k,_ in found},"axiom report")
            for k,ax in found:
                require(not ax or set(ax.split(", "))<={"propext","Classical.choice","Quot.sound"},k)
            print(trace.strip())
    proof=run("leanchecker","--verbose",*modules).decode()
    require(all("replaying "+m in proof for m in modules),"proof replay")
    print(proof.strip())
    print("PASS",len(modules),"modules. External Mathlib imports supplied by the local environment.")


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("lean_peaches",type=Path)
    opts=p.parse_args()
    with TemporaryDirectory(prefix="six-cards-") as d:
        replay(opts.lean_peaches.resolve(),Path(d))
