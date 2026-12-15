"""Generate the logs locally, then ask CLEAN PEACHES to price every question."""
from check import HERE,boards
from pathlib import Path
import hashlib,json,os,subprocess,tempfile




def main(tmp):
    env=os.environ.copy()
    binary=Path(os.environ.get("CLEAN_PEACHES_READER","reader/target/debug/clean-peaches-reader")).resolve()
    def run(*a):
        return json.loads(subprocess.check_output([binary,*a],env=env,cwd=HERE))
    obj=boards(4)
    path=tmp/"family.json"
    path.write_text(json.dumps(obj,separators=(",",":"))+"\n")
    print("board",hashlib.sha256(path.read_bytes()).hexdigest())
    expected={row["id"]:row["answers"] for row in obj["states"]}
    data=tmp/"packet.json"
    for q,k in zip(obj["questions"],[1,11,32,41,41,1023]):
        report=run("--receipt",path,q)
        labels=report["decoder"][0]["answers_in_label_order"]
        assert len(labels)==k==len(set(labels))
        assert len(report["receipts"])==len(expected)==1023
        assert report["fixed_width_bits"]==(k-1).bit_length()
        for row in report["receipts"]:
            assert labels[row["label"]]==expected[row["state"]][q]
        # Channel 1 is the first short interval and channel 2 includes it.
        messages=[]
        for name in ("family1","family3"):
            raw=run("--send-receipt",path,q,name)
            data.write_text(json.dumps(raw))
            assert run("--read-receipt",path,data)["answer"]==expected[name][q]
            messages.append(raw)
        same=messages[0]==messages[1]
        assert same==(q!="both")
        print(q,"labels",k,"bits",report["fixed_width_bits"],"checked",len(expected),
              "families 1 and 3 share the packet",same)


if __name__=="__main__":
    with tempfile.TemporaryDirectory(prefix="rust-") as folder:
        main(Path(folder))
