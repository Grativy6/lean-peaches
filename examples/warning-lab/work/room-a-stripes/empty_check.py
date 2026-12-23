"""A finite check for the twelve-bit counterexample.
Compare a fresh unmodified workshop survey to the moment-based full
and pruned traversals. No count is used when a branch is unresolved.
"""
from pathlib import Path
import hashlib,json,subprocess,sys,tempfile
from local import Census
from prune import run

HERE=Path(__file__).resolve().parent
OUT=HERE.parents[1]/"receipt-archives/2026-12-22-room-a-stripes/empty-check.json"
SURVEY=HERE.parent/"claim-window-roots/survey.cpp"


def check():
    k=4095
    d=k.bit_length()
    with tempfile.TemporaryDirectory(prefix="empty-test-") as folder:
        exe=Path(folder)/'survey'
        subprocess.run(['g++','-std=c++20','-O3','-Wall','-Wextra','-Werror',SURVEY,'-o',exe],
                       timeout=40,check=True)
        text=subprocess.check_output([exe,str(k),str(k)],timeout=160,text=True)
    case,count,visits,unfinished,top=map(int,text.split())
    if case!=k:
        raise ArithmeticError("wrong allowance")
    # The survey has two exit caps. Its count is unusable if either
    # fired. Record the failure, never pass its leaf total forward.
    accepted=count if not unfinished else None
    status="complete" if not unfinished else ("node cap reached" if visits==2000000
                                             else "63-bit ceiling")
    full=Census(k,96)
    n=full.count()
    short=run(k,128)
    shape=Census(k,128)
    degrees=[shape.degree(a,d)[0] for a in range(k+1)]
    zero=[a for a,v in enumerate(degrees) if v==0]
    high=[(a,v) for a,v in enumerate(degrees) if v>1]
    if (accepted is not None and accepted!=n) or n!=short['distinct'] or n!=k or len(zero)<=d or sum(degrees)!=k:
        raise ArithmeticError("unexpected census or stress control")
    return dict(k=k,d=d,count=n,survey=dict(status=status,count=accepted,nodes=visits,open=unfinished,top=top),
                completeNodes=full.nodes,prunedNodes=short["visited"],
                zeros=zero,higher=[list(t) for t in high],
                inputs={p.name:hashlib.sha256(p.read_bytes()).hexdigest()
                  for p in (SURVEY,HERE/"prune.py",HERE/"local.py",Path(__file__))})


if __name__=="__main__":
    data=check()
    if sys.argv[1:]==["--record"]:
        with OUT.open("x") as f:f.write(json.dumps(data,indent=2)+"\n")
    elif sys.argv[1:] or data!=json.loads(OUT.read_bytes()):
        raise ArithmeticError("changed stress result")
    print({k:v for k,v in data.items() if k!='inputs'})
