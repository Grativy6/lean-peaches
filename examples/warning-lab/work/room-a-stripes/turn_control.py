"""Test the sole candidate top digit for each small odd lower block.
One pass uses a two-component recursion. The other directly sums rational
terms to fixed precision, checking that every omitted term is invisible.
"""
from pathlib import Path
from hashlib import sha256
from math import comb
import json,sys

HERE=Path(__file__).resolve()
OUT=HERE.parents[2]/"receipt-archives/2026-12-22-room-a-stripes/turn-control.json"
END=32767
BITS=80
SIZE=1<<BITS


def need(ok,what):
    if not ok:
        raise ArithmeticError(what)


def val(n):
    need(n!=0,"insufficient precision")
    return (n&-n).bit_length()-1


def recurrence():
    # R and V are scaled by 2^16, enough to clear every 2b denominator.
    M=SIZE<<16
    R=V=1<<16
    unit=1
    for b in range(1,END+1):
        a=2*b+1
        inv=pow(a,-1,M)
        e=val(b)
        f=pow(b>>e,-1,M)
        unit=unit*(2*b-1)*f%M
        V=((-1)**(b+1)*f*(1<<(15-e))+R*inv-2*b*V)*inv%M
        R=-2*b*R*inv%M
        need(R==((-1)**b*pow(a*unit,-1,M)<<(16+2*b-b.bit_count()))%M,"regular value")
        yield V,unit%SIZE


def direct():
    # Terms past index 111 have order at least 112-30>80.
    L=BITS+32
    M=1<<L
    odds=[0]
    invsquare=[0]
    fact=[1]
    for n in range(1,2*END+2):
        e=val(n)
        need(e<=15,"denominator")
        odds.append(n>>e)
        invsquare.append((pow(odds[-1],-2,M)<<(32-2*e))%M)
        fact.append(fact[-1]*odds[-1]%SIZE)
    for b in range(1,END+1):
        c=1
        a=2*b+1
        z=invsquare[a]
        for i in range(1,min(b+1,L)):
            c=c*(b+1-i)//i
            z+=((-1)**i*c*invsquare[a-i])<<i
        z%=M
        need(z%(1<<16)==0,"missing denominator precision")
        yield z>>16,fact[2*b]*pow(fact[b],-2,SIZE)%SIZE


def run():
    trace=sha256()
    low=high=0
    peak=-1
    records=[]
    closest=None
    for b,(data,control) in enumerate(zip(recurrence(),direct(),strict=True),1):
        need(control==data,("different recurrence",b))
        V,odd=data
        A=2*b+1
        m=A.bit_length()-1
        tau=b.bit_count()
        S=val(V)
        order=S-16
        q=A-1-tau-order
        trace.update(f"{b} {V} {odd} {q}\n".encode())
        if q<72:
            low+=1
            continue
        high+=1
        need(q>=44+2*m and 2*q>=A+3*m+44,("uncovered",b,q))
        target=min(q-1-m,2*q-3*m-A+1+tau)
        width=min(BITS-S+16,target)
        # R has odd part (-1)^b/(A * odd). Compare the two units directly.
        err=((V>>S)*A*odd-(-1)**b)%(1<<width)
        need(width>=32 and err!=0,("candidate survives",b,A,q,width))
        match=val(err)
        if match>peak:
            peak=match
            records.append([b,A,q,order,target,match])
            closest=dict(terms=min(b+1,BITS+32),scaled=V,unit_binomial=odd,
                         test_bits=width,difference=err)
    need(high+low==END and high==32732,"row count")
    return dict(scope="Single highest bit, lower block A odd below 65536, q>=72. Order comparison is necessary under the written gap proof.",
                first_b=1,last_b=END,recurrence_agreements=END,high=high,too_low=low,
                columns=["b","A","candidate_q","v(V)","required_digits","matching_digits"],
                records=records,closest=closest,trace=trace.hexdigest(),source=sha256(HERE.read_bytes()).hexdigest())


if __name__=="__main__":
    report=run()
    if sys.argv[1:]==["--record"]:
        with OUT.open("x") as f:
            f.write(json.dumps(report,indent=2)+"\n")
    else:
        need(sys.argv[1:]==[] and report==json.loads(OUT.read_bytes()),"changed report")
    print(report["recurrence_agreements"],report["high"],report["records"][-1])
