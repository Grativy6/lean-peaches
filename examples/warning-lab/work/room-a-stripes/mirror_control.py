"""Recover the initial orders independently with binary borrow counts.
Directly evaluate the small binomial rows. Check all original allowances
against the two-bit-address contribution, then inspect the first branches.
"""
from pathlib import Path
from math import comb
from collections import Counter
from hashlib import sha256
import json,sys
import two_bits

HERE=Path(__file__).resolve()
ROOT=two_bits.ROOT
SAVE=ROOT/'mirror-control.json'


def require(cond,why):
    if not cond:
        raise ArithmeticError(why)


def run():
    report=json.loads(two_bits.OUT.read_bytes())
    counts=Counter()
    for q,r,b,B,u,d,eps,N in report["small"]:
        J=1<<r
        A=(1<<q)+J
        cost=r+B.bit_count()+(A-1-B).bit_count()-(A-1).bit_count()
        require(cost==J+r,"borrow")
        order=two_bits.verify_initial(A,B,3*q+5)-q
        require(order+cost+q-2*J==u,"input order")
        require(2*d+eps==(1<<q)+q+u and N==d+eps-J,"depth")
        counts["initial"]+=1
        if cost!=q:
            counts["incorrect_if_borrow_starts_at_r"]+=1
        if q<=10:
            require(two_bits.v(comb(A-1,B)*A)==cost,"direct denominator")
            require(two_bits.v(sum(comb(A,i) for i in range(B+1)))==u+2*J-q,"direct numerator")
            counts["direct"]+=1
    require(counts["initial"]==522 and counts["direct"]==36,"coverage")
    losses=ROOT/"losses.txt"
    old=[tuple(map(int,line.split())) for line in losses.read_text().splitlines()]
    observed=Counter(x[1].bit_count() for x in old)
    for k in range(2,2049):
        prev=sorted((a,d) for m,a,d,*_ in old if k==m and a.bit_count()==2)
        new=sorted((a,d) for v,e,a,d,n,*_ in report["classes"] if n and k%(1<<e)==v)
        require(prev==new,k)
    events=[x for x in json.loads(two_bits.TABLE.read_bytes())["losses"] if x[2]==138 and x[3]==70]
    from local import Census
    traces=[]
    for b,e,addr,d in events:
        tree=Census(b,190)
        trace=[tree.degree(addr,j)[2] for j in range(8,72)]
        require(trace==[3]*6+[2]*57+[0],("return",b,trace))
        traces.append([b,e,[[8,13,3],[14,70,2],[71,71,0]]])
    require(len(traces)==2,"two returns")
    files=[HERE,Path(two_bits.__file__),HERE.with_name("local.py"),two_bits.OUT,two_bits.TABLE,losses]
    return dict(scope="Initial values, the 2..2048 survey, and index paths at the two representatives. No extrapolation from representative to class.",
                orders=dict(counts),old_counts=2047,old_losses_by_number_of_set_address_bits=dict(observed),
                returns=traces,sha256={str(p.relative_to(HERE.parents[2])):sha256(p.read_bytes()).hexdigest() for p in files})


if __name__=="__main__":
    result=run()
    if sys.argv[1:]==["--record"]:
        with SAVE.open("x") as f:
            f.write(json.dumps(result,indent=2)+"\n")
    else:
        require(sys.argv[1:]==[] and json.loads(SAVE.read_bytes())==json.loads(json.dumps(result)),"changed inputs")
    print(result["orders"],result["old_losses_by_number_of_set_address_bits"])
