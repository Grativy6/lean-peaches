"""Test the five different questions in the installed CLEAN PEACHES source.
Packets use temporary storage. Set CLEAN_PEACHES_READER to the Rust executable.
"""
import hashlib,json,os,subprocess,tempfile
from pathlib import Path
from check import HERE


board=HERE/"compare137.json"


def main(tmp):
    env=os.environ.copy()
    binary=Path(os.environ.get("CLEAN_PEACHES_READER","reader/target/debug/clean-peaches-reader")).resolve()
    def run(*a):
        return json.loads(subprocess.check_output([binary,*a],env=env,cwd=HERE))
    results={}
    obj=json.loads(board.read_bytes())
    expected={row["id"]:row["answers"] for row in obj["states"]}
    cases=["n318.p19.d59","n318.p17.d60"]
    data=tmp/"receipt.json"
    for q,bits in (("rule",1),("pair",7),("changedCap",1),("oneTotal",0),("oneTotal318",0)):
        report=run("--receipt",board,q)
        assert report["fixed_width_bits"]==bits
        packets=[run("--send-receipt",board,q,k) for k in cases]
        answers=[]
        for k,p in zip(cases,packets):
            data.write_text(json.dumps(p))
            decoded=run("--read-receipt",board,data)
            assert decoded["answer"]==expected[k][q]
            answers.append(decoded["answer"])
        assert (packets[0]==packets[1])==(bits==0)
        results[q]=packets[0]
        print(q,"bits",bits,"answers",answers,"same packet",packets[0]==packets[1])
    bad=results["rule"].copy()
    bad["question"]="oneTotal"
    data.write_text(json.dumps(bad))
    old=subprocess.run([binary,"--read-receipt",board,data],env=env,cwd=HERE,capture_output=True)
    assert old.returncode!=0
    print("mislabeled old receipt rejected",old.stderr.decode().strip()[:220])


if __name__=="__main__":
    with tempfile.TemporaryDirectory(prefix="rust-") as folder:
        main(Path(folder))
