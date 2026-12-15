"""Exact two-color maximum for 137 pressure links.
Uses only integers. See three.md for proof of the cut argument.
"""
from itertools import product
from math import comb
from paths import up, down, kill_zero, norm2, count, shape, word, walk


D = 136
NUM, DEN = 40397, 10000
NP = [NUM**j for j in range(2*D+1)]
DP = [DEN**j for j in range(2*D+1)]


def schur(p):
    """Verify the squared norm bound for U^2 P (p=2) and U^3 (p=3).
    The matrix has indices 0..136. Tail truncation only reduces entries.
    """
    def row(v, i):
        return sum(comb(2*p, p+i-j)*v[j] for j in range(max(i-p,0), min(i+p,D)+1))
    def majorant(v, i):
        if i:
            return row(v, i)
        return (p==3)*v[0]+2*(row(v,0)-v[0])
    v = [10**6]*(D+1)
    passes = 0
    while majorant(v,0)*DP[p] > NP[p]*v[0]:
        v = [v[0]]+[(row(v,i)*DP[p]+NP[p]-1)//NP[p] for i in range(1,D+1)]
        passes += 1
        assert passes<1000
    assert min(v)>0
    # Only these inequalities matter. The search for a positive vector
    # is untrusted and could be replaced with any other construction.
    assert all(majorant(v,i)*DP[p] <= NP[p]*v[i] for i in range(D+1))
    print("Schur p",p,"steps",passes,"rows",len(v),"first",v[:4],"last",v[-4:])


def scan(bound):
    """Return prefixes of length 134..136 still above bound/1000.
    Each complete U run ends with projection, each D run begins with it.
    Long runs use plain triples before (U) or after (D) that token.
    """
    counts = dict(nodes=0, cuts=0, last=0)
    survivors = []
    def go(f, phase, balance, path):
        counts["nodes"] += 1
        n = len(path)
        assert n<=D and balance<=1
        if 1000*norm2(f,2)*DP[n] <= bound*NP[n]:
            counts["cuts"] += 1
            counts["last"] = max(counts["last"],n)
            return
        if n>=D-2:
            survivors.append(path)
            return
        if phase=="rise":
            for a in (1,2,3):
                if balance+a>1:
                    break
                f=up(f)
                go(kill_zero(f),"fall",balance+a,path+"U"*a)
            if balance+4<=1:
                go(f,"rise",balance+3,path+"UUU")
        elif phase=="fall":
            f=kill_zero(f)
            for b in (1,2,3):
                f=down(f,2)
                go(f,"valley",balance-b,path+"D"*b)
        else:
            assert phase=="valley"
            go(f,"rise",balance,path)
            go(down(down(down(f,2),2),2),"valley",balance-3,path+"DDD")
    go((1,), "rise", 0, "")
    go((1,), "rise", -1, "D")
    # Any additional initial D steps leave e0 fixed, so two suffice.
    assert 1000*DP[2]<=bound*NP[2]
    print("threshold", bound, "per thousand", counts, "survivors",len(survivors))
    return set(survivors)


def dual(s):
    return s[::-1].translate(str.maketrans("UD","DU"))


def solve():
    schur(2)
    schur(3)
    # A length-one projected token has squared norm <= 4.
    assert 4*DEN < NUM
    seed = (1,2)+tuple(2+2*(i//2) for i in range(1,D-1))
    lower = count(seed,2)
    assert walk(word(seed),2)==lower
    assert not scan(118)
    assert 10**6 * lower**2 * DP[2*D] > 114*118*NP[2*D]
    keep = scan(114)
    trials = set()
    for left,right in product(keep, repeat=2):
        middle = 2*D-len(left)-len(right)
        assert 0<=middle<=4
        for letters in product("UD",repeat=middle):
            s=left+"".join(letters)+dual(right)
            if s.count("U")!=D:
                continue
            z=tuple(i-j for j,i in enumerate(k for k,ch in enumerate(s) if ch=="D"))
            if not all(x<=j+1 for j,x in enumerate(z)):
                continue
            assert shape(s)==z and word(z)==s
            trials.add(z)
    scored=[]
    for z in trials:
        value=count(z,2)
        assert walk(word(z),2)==value
        scored.append((value,z))
    best=max(x for x,z in scored)
    assert best>=lower
    print("full candidates",len(scored),"seed",lower)
    print("optimum",best,"bits",(best-1).bit_length())
    for value,z in sorted(scored,reverse=True):
        if value==best:
            print("maximizer",word(z))
    return best

if __name__=="__main__":
    solve()
