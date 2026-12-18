"""An isolated worker gets only one JSON message. No tick number or transcript
unless the chosen policy explicitly supplies history. This is a counter model.
"""
import json
import math
from pathlib import Path
import subprocess
import sys

BASE=17


def is_prime(n):
    return n>=2 and all(n%d != 0 for d in range(2,math.isqrt(n)+1))


def joint_count(n):
    # Count individual simultaneous hits, independent of a precomputed gap.
    low=events=0
    for x in range(2,n+1):
        low+=is_prime(x)
        if is_prime(x) and is_prime(low):
            events+=1
    return events


def next_worker(msg):
    c=msg["advance"]
    mode=msg["policy"]
    if mode=="record-only":
        start=BASE
    elif mode=="next-only":
        # Canonical position consistent with the one-step prediction.
        start=BASE
        while (joint_count(start+1)!=joint_count(start))!=msg["label"]:
            start+=1
    elif mode=="block":
        start=BASE+c*msg["label"]
    elif mode=="transcript":
        start=BASE+c*len(msg["prior"])
    else:
        raise ValueError("Unknown policy")
    value=joint_count(start)
    if value!=msg["reading"]:
        raise ValueError("Inconsistent restored position")
    end=start+c
    now=joint_count(end)
    receipt={"policy":mode,"advance":c,"reading":now}
    if mode=="block":
        receipt.update(levels=msg["levels"],label=(msg["label"]+1)%msg["levels"])
    if mode=="next-only":
        receipt.update(label=joint_count(end+1)!=now)
    if mode=="transcript":
        receipt.update(prior=msg["prior"]+[now])
    return {"from":start,"to":end,"receipt":receipt}


def run(mode,c,*,levels=1):
    msg={"policy":mode,"advance":c,"reading":4}
    if mode=="block":
        msg.update(levels=levels,label=0)
    if mode=="next-only":
        msg.update(label=False)
    if mode=="transcript":
        msg.update(prior=[])
    history=[]
    seen={}
    while True:
        raw=json.dumps(msg,sort_keys=True)
        # The parent audits the run. A repeated input proves a deterministic cycle.
        if raw in seen:
            return {"status":"cycle","repeated_input_at":seen[raw],"history":history}
        if len(history)>=20:
            raise RuntimeError("Unexpected experiment length")
        seen[raw]=len(history)
        task=subprocess.run([sys.executable,"-I","-B",str(Path(__file__).resolve()),"--worker"],
                            input=raw,capture_output=True,text=True,check=True)
        row=json.loads(task.stdout)
        history.append({"input":msg,**row})
        msg=row["receipt"]
        if msg["reading"]!=4:
            return {"status":"exit","history":history}


def main(path):
    if path.exists():
        raise ValueError("Choose a fresh path")
    runs={}
    for mode,advance,levels in [
        ("record-only",1,1),("next-only",1,2),("block",1,8),("block",1,14),
        ("record-only",7,1),("block",7,2),("record-only",14,1),("transcript",1,1)
    ]:
        key=f"{mode}-c{advance}-m{levels}"
        result=run(mode,advance,levels=levels)
        runs[key]=result
        trace=result["history"]
        print(key,len(trace),result["status"],trace[-1]["receipt"]["reading"])
        should_leave=(mode=="transcript") or (levels*advance>=14)
        if (result["status"]=="exit")!=should_leave:
            raise RuntimeError("Unexpected clock behavior")
        if should_leave:
            if trace[-1]["to"]!=31 or len(trace)*advance!=14 or trace[-1]["receipt"]["reading"]!=5:
                raise RuntimeError("Wrong exit")
        elif result["repeated_input_at"]!=0:
            raise RuntimeError("Wrong cycle")
        if any(q["input"]["reading"]!=joint_count(q["from"]) for q in trace):
            raise RuntimeError("Invalid current reading")
    # The result-only policy can save only the visible number with no loss
    # if the position remains in the caller. Check this control after each tick.
    visible=[joint_count(n) for n in range(17,32)]
    if visible != [4]*14+[5]:
        raise RuntimeError("The reference plateau changed")
    print("Uninterrupted control",visible)
    print("Fresh processes",sum(len(r["history"]) for r in runs.values()))
    with path.open("x") as f:
        json.dump({"runs":runs,"passive":visible},f,indent=2)
        f.write("\n")


if __name__=="__main__":
    if sys.argv[1:]==["--worker"]:
        print(json.dumps(next_worker(json.load(sys.stdin)),sort_keys=True))
    elif len(sys.argv)==2:
        main(Path(sys.argv[1]))
    else:
        raise SystemExit("Use python -B cold.py OUTPUT.json")
