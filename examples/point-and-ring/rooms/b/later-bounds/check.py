"""Cross-check the exact decoder and generate a small local comparison.
Only a prior Room B receipt is read. No existing file is replaced.
"""
import hashlib,json,sys
from fractions import Fraction as Q
from math import factorial
from pathlib import Path

HERE=Path(__file__).resolve().parent
INPUT=HERE.parent/"one-total/compare137.json"


def pass_total(n,b):
    if n is None:
        return b==0
    return b<=400 and (n+1)*21747000*b<=(995499-150*b)**2


def cutoff(n):
    return max(b for b in range(401) if pass_total(n,b))


def cutoff_code(b,t,d):
    if b<=t:
        return 0
    left=t//2+1
    lost=max(0,(b-t+1)//2-(left+1))
    return d-min(max(d-left,0),lost)


def count(b,t):
    if b<=t:
        return 1
    # Count the distinguishable ends and at most one uninformative middle.
    return min(b//2+1,2*(t//2)+3 if b%2==0 else t+2)


def profile(b,t,d):
    if b<=t:
        return "always"
    pressure=t-2*d
    turn=(t-(b-2*d))//2
    return f"P{max(pressure,-1)} T{max(turn,-1)}"


def unpack(s,t,u,v):
    if s=="always":
        return True
    x,y=(int(k[1:]) for k in s.split())
    return u<=x or v<=y or u+2*v<=t


def inventory():
    # Exact at the cap where a visible total first fails. Include every
    # possible threshold for b=137, even thresholds skipped by the integer rule.
    for b in range(1,401):
        n=(995499-150*b)**2//(21747000*b)
        assert pass_total(n-1,b) and not pass_total(n,b)
        assert pass_total(n,b//2)
        t=cutoff(n)
        s={profile(b,t,d) for d in range(b//2+1)}
        assert len(s)==b//2+1
    for b in [0,1,2,3,4,11,30,136,137,138,385,399,400]:
        for t in range(401):
            pairs={(profile(b,t,d),cutoff_code(b,t,d)) for d in range(b//2+1)}
            assert len(pairs)==count(b,t)==len({u for u,_ in pairs})
            assert {i for _,i in pairs}==set(range(count(b,t)))
    print("first missing cap verified for 1..400, code and size for 13 totals x 401 thresholds")


def make_board():
    source=json.loads(INPUT.read_bytes())
    print("prior board",hashlib.sha256(INPUT.read_bytes()).hexdigest())
    caps={"follow318":318,"follow319":319,"follow1504":1504,"uncapped":None}
    subjects={q:f"All OneTotal answers to later tightening at cap {v}, with -1 denoting no threshold." for q,v in caps.items()}
    subjects["uncapped"]="All OneTotal answers to later tightening with no supplied count."
    subjects.update({
      "capAlone":"Does the original total pass with n=319?",
      "pressure18":"Does OneTotal pass at n=319 after a pressure upper bound of 18 ppm?",
      "turn59":"Does OneTotal pass at n=319 after a turn shortfall bound of 59 ppm?",
      "band321":"Does the separate through321 theorem guarantee the band at cap 319?",
      "split":"Which original pair was supplied?"})
    thresholds={q:cutoff(n) for q,n in caps.items()}
    rows=[]
    for r in source["states"]:
        if r["reading"]!="318/137":
            continue
        p,d=map(int,r["answers"]["pair"].split("/"))
        b=p+2*d
        assert b==137
        answers={q:profile(b,t,d) for q,t in thresholds.items()}
        for q,u,v in [("capAlone",137,137),("pressure18",18,137),("turn59",137,59)]:
            answers[q]="inside" if pass_total(319,min(p,u)+2*min(d,v)) else "open"
        assert p+2*d<=137 and 319<=321
        answers["band321"]="inside"
        answers["split"]=f"{p}/{d}"
        rows.append({"id":f"p{p}.d{d}","reading":"137","answers":answers})
    assert len(rows)==69 and len({r['id'] for r in rows})==69
    for q,t in thresholds.items():
        # Truth tables compare the inequalities directly with every stored label.
        # A value over 137 has exactly the same effect as 137 on this fiber.
        signatures=set()
        for r in rows:
            p,d=map(int,r["answers"]["split"].split("/"))
            answer=r["answers"][q]
            fields=None if answer=="always" else tuple(int(k[1:]) for k in answer.split())
            def check(u,v):
                total=min(p,u)+2*min(d,v)
                ok=pass_total(caps[q],total)
                via=fields is None or u<=fields[0] or v<=fields[1] or u+2*v<=t
                assert ok==via
                return ok
            signatures.add(bytes(check(u,v) for u in range(138) for v in range(138)))
            assert unpack(answer,t,18,137)==check(18,137)
        assert len(signatures)==count(137,t)==len({r["answers"][q] for r in rows})
        print(q,"cutoff",t,"responses",len(signatures),"extra bits",(len(signatures)-1).bit_length())
    print("verified",4*69*138**2,"update decisions")
    for r in rows:
        if r["id"] in ["p19.d59","p17.d60"]:
            print(r["id"],r["answers"])
    return {"questions":list(subjects),"states":rows,"subjects":subjects}


def check_constant():
    S=Q(196297,73728)
    half=sum(Q(1,2**j*factorial(j)) for j in range(9))+2*Q(1,2**9*factorial(9))
    assert half<Q("1.649")
    top=S/280+Q(".04")*(Q("1.649")-Q("1.6484375"))+Q("70.5")*137/10**6
    print("peak loss upper",float(top),"cap 321 price",322*21747000*137,"allowance",980699**2)
    assert top<Q(".0193") and 322*21747000*137<=980699**2<323*21747000*137


if __name__=="__main__":
    inventory()
    check_constant()
    board=make_board()
    path=HERE/"follow137.json"
    assert json.loads(path.read_bytes())==board
