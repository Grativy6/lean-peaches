"""Replay a six-world question table with the local Rust reader.
This is a finite teaching set. The signed-mixture theorems are separate.
"""
from fractions import Fraction as Q
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import tempfile
from check import inner, turn, check

HERE=Path(__file__).resolve().parent
ROOT=Path(os.environ.get("CLEAN_PEACHES_READER","reader/target/debug/clean-peaches-reader")).resolve()
keys=["peak-at-two","turn-sign","which-flow"]
basis={
    "reference":[(Q(1),2)],
    "overlap":[(Q(-45,49),1),(Q(175,49),2),(Q(-108,49),4)],
    "wide":[(Q(15,8),4)]
}


def build(setting):
    states=[]
    for name,f in basis.items():
        for sign in [1,-1]:
            flow=[(sign*c,a) for c,a in f]
            label=name+(".plus" if sign>0 else ".minus")
            p=inner(flow,flow,1)
            u=turn(flow,1,Q(5,2))
            v=turn(flow,Q(3,2),3)
            w=turn(flow,Q(3,2),Q(5,2))
            t=turn(flow,1,3)
            check(u+v-w==t and t*sign>0,"turns")
            signals={"pressure":[p],"signed":[t],"pieces":[p,u,v],
                     "chord":[p,abs(t)],"all":[p,u,v,w]}
            answers=dict(zip(keys,["yes" if name=="reference" else "no",
                                  "+" if sign>0 else "-",label],strict=True))
            states.append({"id":label,"reading":"|".join(map(str,signals[setting])),
                           "answers":answers})
    return {"questions":keys,"states":states}


def run(setting,path,reader):
    table=json.loads(path.read_text(encoding="utf8"))
    check(table==build(setting),"encoded values")
    costs=[]
    for key in keys:
        groups={}
        for row in table["states"]:
            groups.setdefault(row["reading"],set()).add(row["answers"][key])
        size=max(map(len,groups.values()))
        result=json.loads(subprocess.check_output(
            [reader,"--receipt",path,key],cwd=HERE))
        check((result["states"],result["reachable_readings"],result["labels_needed"],
               result["fixed_width_bits"])==(6,len(groups),size,(size-1).bit_length()),key)
        enc={r["state"]:r["label"] for r in result["receipts"]}
        dec={r["reading"]:r["answers_in_label_order"] for r in result["decoder"]}
        for row in table["states"]:
            i=enc[row["id"]]
            check(0<=i<size and dec[row["reading"]][i]==row["answers"][key],(setting,key,row))
        costs.append((size-1).bit_length())
    return costs


if __name__=="__main__":
    reader=ROOT.resolve()
    print("reader SHA-256",sha256(reader.read_bytes()).hexdigest())
    print("additional fixed-width bits",keys)
    with tempfile.TemporaryDirectory(dir=HERE,prefix="turn-") as folder:
        for name in ("pressure","signed","pieces","chord","all"):
            if name=="pieces":
                f=HERE/"turns.board.json"
            else:
                f=Path(folder)/(name+".board.json")
                with f.open("x",encoding="utf8") as stream:
                    json.dump(build(name),stream)
            print(name,run(name,f,reader))
    print("15 questions, all 90 decoded answers checked")
