"""Test the later-bound questions in the installed CLEAN PEACHES source.
Packets use temporary storage. Set CLEAN_PEACHES_READER to the Rust executable.
"""
import hashlib,json,os,subprocess,tempfile
from pathlib import Path
from check import HERE


board=HERE/"follow137.json"


def main(tmp):
    env=os.environ.copy()
    binary=Path(os.environ.get("CLEAN_PEACHES_READER","reader/target/debug/clean-peaches-reader")).resolve()
    def run(*a):
        return json.loads(subprocess.check_output([binary,*a],env=env,cwd=HERE))
    results={}
    obj=json.loads(board.read_bytes())
    expected={row["id"]:row["answers"] for row in obj["states"]}
    pairs=[("p19.d59","p17.d60"),("p105.d16","p31.d53"),("p137.d0","p135.d1")]
    data=tmp/"receipt.json"
    for q,bits in (("capAlone",0),("pressure18",1),("turn59",1),("split",7),
                   ("follow318",0),("follow319",7),("follow1504",5),("uncapped",1),("band321",0)):
        report=run("--receipt",board,q)
        assert report["fixed_width_bits"]==bits and report["reachable_readings"]==1
        labels=report["decoder"][0]["answers_in_label_order"]
        assert len(labels)==len(set(labels))==len({d[q] for d in expected.values()})
        assert len(report["receipts"])==len(expected)==69
        for row in report["receipts"]:
            assert labels[row["label"]]==expected[row["state"]][q]
        print(q,"bits",bits,"labels",len(labels),"verified rows",len(expected))
        for pair in pairs:
            packets=[run("--send-receipt",board,q,k) for k in pair]
            for k,packet in zip(pair,packets):
                data.write_text(json.dumps(packet))
                assert run("--read-receipt",board,data)["answer"]==expected[k][q]
            assert (packets[0]==packets[1])==(expected[pair[0]][q]==expected[pair[1]][q])
            if q=="follow319" and pair==pairs[0]:
                results[q]=packets[0]
    bad=results["follow319"].copy()
    bad["question"]="band321"
    data.write_text(json.dumps(bad))
    old=subprocess.run([binary,"--read-receipt",board,data],env=env,cwd=HERE,capture_output=True)
    assert old.returncode!=0
    print("mismatched rule rejected",old.stderr.decode().strip()[:220])


if __name__=="__main__":
    with tempfile.TemporaryDirectory(prefix="rust-") as folder:
        main(Path(folder))
