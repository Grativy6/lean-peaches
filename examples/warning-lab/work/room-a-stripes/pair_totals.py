"""Evaluate selected full deficits using the existing cost-limited recurrence.
A bound or precision failure is an error. Nothing is saved on a partial run.
"""
from pathlib import Path
import sys,json
from hashlib import sha256
import local
import prune

HERE=Path(__file__).resolve()
ROOT=HERE.parents[2]/"receipt-archives/2026-12-22-room-a-stripes"
SOURCE=ROOT/"fresh-pair.json"
OUT=ROOT/"pair-totals.json"


def need(ok,msg):
    if not ok:
        raise ArithmeticError(msg)


def check():
    cases=json.loads(SOURCE.read_bytes())["rows"]
    selected=[r for r in cases if r['base']==1 and r['t']==1 and 3<=r['m']<=5]
    need([r['address'] for r in selected]==[34,66,130],"example set")
    reports=[]
    for case in selected:
        bits=2*case['bits']+40
        result=prune.run(case['remainder'],bits)
        need(result['losses']==[[case['address'],case['depth'],2]],result)
        need(result['distinct']+2==result['k'] and result['k']<1<<case['depth'],"unequal totals")
        print(case['address'],result['k'],result['distinct'],result['visited'],result['deepest'],flush=True)
        reports.append(dict(precision=bits,**result))
    return dict(scope="Whole root counts at three individual inputs, via normalized moments and pruned recursion. No claim about higher bits.",
                reports=reports,sha256={p.name:sha256(p.read_bytes()).hexdigest() for p in
                (SOURCE,HERE,Path(prune.__file__),Path(local.__file__),ROOT/'SearchAudit.json')})


if __name__=="__main__":
    results=check()
    if sys.argv[1:]==["--record"]:
        with OUT.open("x") as f:
            f.write(json.dumps(results,indent=2)+"\n")
    else:
        need(sys.argv[1:]==[] and results==json.loads(OUT.read_bytes()),"report mismatch")
