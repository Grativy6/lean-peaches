"""The odd base has a central lift. Evaluate the two sums at full
three-bit addresses using modular binomial coefficients, not the
leading-term prediction on which the theoretical obstruction rests.
"""
import sys,json
from pathlib import Path
from hashlib import sha256

HERE=Path(__file__).resolve()
OUT=HERE.parents[2]/"receipt-archives/2026-12-22-room-a-stripes/central-slopes.json"


def check(cond,label):
    if not cond:
        raise ArithmeticError(label)


def val(n):
    check(n>0,"value zero")
    return (n&-n).bit_length()-1


def sample(q,z):
    A=(1<<q)+1
    d=(1<<q)+q-1
    k=(1<<(q-1))+(z<<(d-1))
    a=A+(1<<d)
    m=2*d+9
    check(k>a or z==1,"central point")
    # 2^d H and 2^(2d) V are integral sums. Past i=m the
    # unscaled denominators cost at most d until i reaches a.
    check(m<a and m<k,"cutoff")
    H=V=0
    M=1<<m
    unit=1
    cost=0
    for i in range(m):
        if i:
            x=k+1-i
            cost+=1+val(x)-val(i)
            unit=-unit*(x>>val(x))*pow(i>>val(i),-1,M)%M
        check(cost>=i,"weight")
        gap=a-i
        price=d-val(gap)
        if cost+price>=m:
            continue
        inv=pow(gap>>val(gap),-1,M)
        H+=(unit*inv)<<(price+cost)
        V+=(unit*inv*inv)<<(2*price+cost)
    H%=M
    V%=M
    check(not V%(1<<(2*d-q)),"quadratic scale")
    residue=(V>>(2*d-q))%8
    check(residue==(5*z-1)%8,("quadratic",q,z,residue))
    if residue==0:
        check(z%8==5 and val(H)==2*d+4-q,("linear",q,z))
    return [q,d,z,residue,None if H==0 else val(H)-d]


def results():
    rows=[sample(q,z) for q in range(7,11) for z in range(1,16,2)]
    return dict(scope="Finite checks at three-one-bit addresses with r=0. Null is a value above the chosen precision.",
                columns=["q","d","z","2^q V modulo 8","order H or null"],
                rows=rows,sha256=sha256(HERE.read_bytes()).hexdigest())


if __name__=="__main__":
    data=results()
    if sys.argv[1:]==["--record"]:
        with OUT.open("x") as f:
            f.write(json.dumps(data,indent=2)+"\n")
    else:
        check(sys.argv[1:]==[] and data==json.loads(OUT.read_bytes()),"record changed")
    print(len(data["rows"]),[z for z in data["rows"] if not z[3]])
