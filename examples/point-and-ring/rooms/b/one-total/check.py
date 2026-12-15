"""Independent exact rational check of the series estimate and board rows.

This reads the existing 137 example from the released table. It never edits the original.
The two additional questions are recomputed against the existing answers.
"""
from fractions import Fraction as Q
from pathlib import Path
from math import factorial
from hashlib import sha256
import sys,json

HERE=Path(__file__).resolve().parent
SHARED=HERE/"compare137.json"


def price():
    a=[Q(1,2**j*factorial(j)) for j in range(5)]
    coeff=[a[j]+(a[j+1] if j+1<len(a) else 0) for j in range(5)]
    S=sum(x*x for x in coeff)
    half=sum(Q(1,2**j*factorial(j)) for j in range(9))
    half+=2*Q(1,2**9*factorial(9))
    assert half<Q("1.649")
    bound=S/598+Q(".04")*(Q("1.649")-sum(a))
    print("coefficients",*(str(x) for x in coeff))
    print("sum squares",S,"intercept bound",bound,"ppm",float(10**6*bound))
    assert bound<Q(".0045")


def cutoff(b,d):
    return (995499-150*b-d)**2//(21747000*b)


def old(n,b,d):
    return b<=400 and (n+1)*21747000*b<=(995499-150*b-d)**2


def table():
    count=extra=exceptions=0
    for b in range(401):
        for d in range(b//2+1):
            count+=1
            if not b:
                assert old(10**20,b,d)
                continue
            h=cutoff(b,d)
            assert old(h-1,b,d) and not old(h,b,d)
            assert old(h-1,b,0)
            assert cutoff(b,0)-h in (0,1)
            extra+=cutoff(b,0)-h
        if b and cutoff(b,0)!=cutoff(b,b//2):
            n=cutoff(b,0)-1
            flags=[old(n,b,d) for d in range(b//2+1)]
            print("total",b,"cap",n,"first old miss",flags.index(False),"new passes",len(flags))
            exceptions+=1
    assert count==40401 and exceptions==17
    print("splits",count,"exceptional totals",exceptions,"extra passing (n,p,d) triples",extra)


def reports():
    data=json.loads(SHARED.read_bytes())
    print("source sha256",sha256(SHARED.read_bytes()).hexdigest())
    names=["oneTotal","oneTotal318"]
    data["questions"]=[q for q in data["questions"] if q not in names]+names
    data["subjects"].update({
        names[0]:"Does RingLab.OneTotal.sound_total certify the band at the stated cap?",
        names[1]:"Does RingLab.OneTotal.sound_total certify the same report at cap 318?"})
    assert len(data["states"])==207
    counts={n:[0,0] for n in (317,318,319)}
    for row in data["states"]:
        n,b=map(int,row["reading"].split("/"))
        a=row["answers"]
        p,d=map(int,a["pair"].split("/"))
        assert b==137 and p+2*d==b
        for target,k,k2 in [(n,"rule",names[0]),(318,"changedCap",names[1])]:
            ref="inside" if old(target,b,d) else "open"
            assert a[k]==ref
            a[k2]="inside" if old(target,b,0) else "open"
        counts[n][0]+=a["rule"]=="inside"
        counts[n][1]+=a[names[0]]=="inside"
    assert counts=={317:[69,69],318:[60,69],319:[0,0]}
    print("passing by cap before and after",counts)
    for name in data["questions"]:
        buckets={}
        for row in data["states"]:
            buckets.setdefault(row["reading"],set()).add(row["answers"][name])
        k=max(map(len,buckets.values()))
        print(name,"largest fiber has",k,"answers,", (k-1).bit_length(),"extra bits")
    assert data==json.loads(SHARED.read_bytes())


if __name__=="__main__":
    price()
    table()
    reports()
