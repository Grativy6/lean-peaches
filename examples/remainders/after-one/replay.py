"""Replay the one-removal proofs against the published remainder reader proofs."""
import argparse
from hashlib import sha256
import json, os, re, subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

PIN = "cb08fefaf062a10759ee1b7e7bbab92175e730f8"
LOCAL = Path(__file__).resolve().parent
PUBLIC = ["CleanPeaches.Translation.Residue"]
DESK_A = {
    "Common": "c6b552cebb2bcd75b8dd4cfe480315fc26c6ee8a1b7595ddf570ebbbb8992e79",
    "Anchor": "fd63aee297134d21c655590a86cdb2f6116b3c8cb7d770a1097d699c257bc2eb",
    "Price": "c5d16ece67e428eb99f3ef7cc670358298be0986b14ac5d60e4b717528b8551e",
    "Shifts": "5e3458b6608d75c56f0962eca1af29299919931fe380a35833c68c8538c5a40a",
    "Alphabet": "3f39a1ea32674ac4d6dc9934df4ecbd8dcdd74d31df9c8352e2728c570fce0c2",
    "Examples": "5e002940b233ffe6f648978d4256eac7d1b4d4976cc492d28d0bf8ac5f662d51",
    "Overlap": "0058accaaf2e4cf5590be65ee16528c094c60c6f48710be81bc253d54c62024a",
    "Copies": "e3c45aaeb098e41ada0a557c1e5913216b1fdd0d79a43075c8517f62308cb6bc",
    "Ledger": "4ab84ed5344ddef58b6996a5e47c409db7610937be28c5ee5ef8e75657389c48"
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
            found = re.findall(r"'PrimeWorkshop\.(?:Common|Ledger)\.(\w+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",trace)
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
    with TemporaryDirectory(prefix="after-one-") as d:
        replay(opts.lean_peaches.resolve(),Path(d))
