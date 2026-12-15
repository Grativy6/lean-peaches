"""Integer controls for the colored marks, with optional Rust receipt testing."""
import argparse
from collections import Counter
from itertools import product
import json
from math import prod,gcd
from pathlib import Path
from subprocess import check_output

HERE = Path(__file__).resolve().parent
PRIMES = (2,3,5,7)


def factors(v):
    # All inputs to the controls come from this fixed vocabulary.
    names = {p for p in PRIMES if v%p == 0}
    for p in names:
        while v%p == 0:
            v //= p
    assert v == 1
    return names


def record(b,g):
    c = gcd(b,g)
    a,d = b//c,g//c
    hidden = factors(c) - factors(a*d)
    return a,d,c,hidden


def marks():
    vocab = [prod(p**k for p,k in zip(PRIMES,exps)) for exps in product(range(3), repeat=4)]
    for b,g in product(vocab,repeat=2):
        a,d,c,lost = record(b,g)
        assert gcd(a,d)==1 and (a*c,d*c)==(b,g)
        assert factors(a*d) | lost == factors(b) | factors(g)
    # Compare concatenation to an independent per-prime count model.
    rows = []
    for power in product(range(2),repeat=8):
        left,right = power[:4],power[4:]
        b = prod(p**e for p,e in zip(PRIMES,left))
        g = prod(p**e for p,e in zip(PRIMES,right))
        rows.append((left,right,*record(b,g)))
    for (l,r,a,d,c,x),(u,v,h,k,t,y) in product(rows,repeat=2):
        denom = d*k
        numer = a*h
        cross = gcd(numer,denom)
        outcome = (numer//cross,denom//cross,c*t*cross)
        lost = ((x|y|factors(a*d*h*k))-factors(outcome[0]*outcome[1]))
        ac = tuple(i+j for i,j in zip(l,u))
        bc = tuple(i+j for i,j in zip(r,v))
        expected = tuple(prod(p**op(i,j) for p,i,j in zip(PRIMES,ac,bc)) for op in
                         (lambda i,j:max(i-j,0),lambda i,j:max(j-i,0),min))
        assert outcome==expected
        assert lost == {p for p,i,j in zip(PRIMES,ac,bc) if i==j and i}
    print(len(vocab)**2,"pairs and", len(rows)**2,"merges passed")


def finite(reader):
    paths = json.loads((HERE/"trails.json").read_text())
    src = HERE/"questions.json"
    board = json.loads(src.read_text())
    assert set(paths)=={s["id"] for s in board["states"]}
    for row in board["states"]:
        trail = [[2,"blue"],[3,"blue"]]+paths[row["id"]]
        assert all(p in PRIMES and side in ("blue","green") for p,side in trail)
        b,g = (prod(p for p,side in trail if side==s) for s in ("blue","green"))
        a,d,c,lost = record(b,g)
        counts = Counter(p for p,_ in trail)
        assert row["reading"]==f"{a}/{d}"
        assert row["answers"] == {
            "net":row["reading"],"five":"yes" if 5 in counts else "no",
            "names":",".join(map(str,sorted(counts))),"common":str(c),
            "products":f"{b}/{g}",
            "last-five":next((s for p,s in reversed(trail) if p==5),"none")}
    for question,expected in zip(board["questions"],(0,1,2,3,3,2),strict=True):
        cases = {s["id"]:s["answers"][question] for s in board["states"]}
        assert (len(set(cases.values()))-1).bit_length()==expected
        if reader:
            answer=json.loads(check_output([reader,"--receipt",src,question]))
            assert answer["fixed_width_bits"]==expected
            labels=answer["decoder"][0]["answers_in_label_order"]
            assert {r["state"]:labels[r["label"]] for r in answer["receipts"]}==cases
        print(question,expected,"bits")


def one_side():
    tested = 0
    for m in range(2,138):
        # For any u, divisibility of u*c and c depends only on their
        # residues modulo m. Checking 1..m covers all positive values.
        reliable = [False]+[all((u*c % m == 0)==(c % m == 0) for c in range(1,m+1))
                           for u in range(1,m+1)]
        assert all(reliable[u]==(gcd(u,m)==1) for u in range(1,m+1))
        primes = [p for p in range(2,m+1) if m%p==0 and
                  all(p%t for t in range(2,p))]
        assert all(reliable[1:m]) == (primes == [m])
        # Exhaust this bounded family of reduced fractions. The Lean
        # theorem handles the universal quantifier over the two sides.
        always = all(reliable[u] or reliable[v] for u in range(1,m+1)
                     for v in range(1,m+1) if gcd(u,v)==1)
        assert always == (len(primes)==1)
        tested += m*m
    print(tested, "side/factor residue pairs through 137 passed")


def feed():
    from fractions import Fraction
    answers = []
    for a,b in product("LSI",repeat=2):
        tag = (a!="I",b!="I")
        coefficient = int(a=="L")-int(b=="L")
        for x in (Fraction(1,2),4,5,7,137):
            num,den=(x if k=="L" else 5 for k in (a,b))
            assert Fraction(6*num)/den == 6*(Fraction(x)/5)**coefficient
        answers.append((coefficient,tag,"L" not in (a,b)))
    assert len(set(answers))==9 and len({r[:2] for r in answers})==8
    print("Nine live, saved or independent choices passed")


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions")
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--reader",type=Path)
    finite(ap.parse_args().reader)
    marks()
    one_side()
    feed()
