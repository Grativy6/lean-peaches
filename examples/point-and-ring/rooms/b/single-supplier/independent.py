"""Independent two-color calculation on 137 links.
Exact positive pivots instead of a Schur vector, whole run lengths
instead of a token tree, and a different rational bound.
"""
from fractions import Fraction as Q
from hashlib import sha256
from math import comb
from pathlib import Path
from itertools import accumulate, product

N = 136
R = Q(403961,100000)


def pivots(p):
    # H=diag(1,2,2,...) clears the square roots.
    # T is the finite upper Pascal band with the first column omitted
    # for short U runs ending at a peak.
    def entry(i,j):
        if i==j==0 and p<3:
            return 0
        return comb(p,j-i) if i<=j<=i+p else 0
    def gram(i,j):
        return sum((1+(k>0))*entry(i,k)*entry(j,k)
                   for k in range(max(i,j),min(N,i+p,j+p)+1))
    band=[{j:R**p*(1+(i>0))*(i==j)-gram(i,j)
           for j in range(i,min(N,i+p)+1)} for i in range(N+1)]
    for i in range(N+1):
        pivot=band[i][i]
        assert pivot>0
        for j in range(i+1,min(N,i+p)+1):
            mult=band[i][j]/pivot
            for k in range(j,min(N,i+p)+1):
                band[j][k]-=mult*band[i][k]
    print(p,"step band passed",len(band),"positive rational pivots")


def trim(cut):
    thresholds=[(cut*R**j).__floor__() for j in range(N+1)]
    keep=set()
    # Store an integer vector charging two on each return to zero.
    # Each branch chooses an entire run. For each residue of its length
    # modulo three, stop when three further like letters cannot help.
    stack=[("",0,True,[1]),("D",-1,True,[1])]
    assert 1<=thresholds[2]
    tried=0
    while stack:
        text,balance,rise,v=stack.pop()
        finished=set()
        h=len(text)
        for j in range(1,N-h+1):
            if rise:
                if balance+j>1:
                    break
                v=[v[0]]+[v[i-1]+v[i] for i in range(1,len(v))]+[v[-1]]
                name=text+"U"*j
            else:
                v=[v[0]+2*v[1]]+[v[i]+v[i+1] for i in range(1,len(v)-1)]+[v[-1]]
                name=text+"D"*j
            if j%3 in finished:
                continue
            tried+=1
            h2=2*sum(t*t for t in v[1:])
            lim=thresholds[h+j]
            if v[0]*v[0]+h2<=lim:
                finished.add(j%3)
                if len(finished)==3:
                    break
                continue
            if len(name)>=N-2:
                # For U, include the unprojected prefix as well, in case
                # this is the middle of a longer rising run.
                keep.add(name)
            elif rise:
                if h2>lim:
                    stack.append((name,balance+j,False,[0]+v[1:]))
            else:
                stack.append((name,balance-j,True,v))
    print("bound",cut,"run checks",tried,"boundary strings",len(keep))
    return keep


def counts(s):
    # Independent forward count. A fresh mark is required at every
    # jump of the upper cutoff. Double a choice that starts a new color.
    total=s.count("U")
    if total!=N:
        return 0
    ix=0
    old=0
    u=0
    active=[1]
    for ch in s:
        if ch=="U":
            u+=1
            if u>ix+1:
                return 0
        else:
            ix+=1
            delta=u-old
            source=active+[0]*delta
            active=list(accumulate(source))
            if delta:
                for k in range(old,u):
                    active[k]*=2
                active[u]=0
            old=u
    return sum(active)


def solve():
    for p in [1,2,3]:
        pivots(p)
    cutoff1,cutoff2=Q(1185,10000),Q(114,1000)
    assert not trim(cutoff1)
    keep=trim(cutoff2)
    candidates=set()
    for start,end in product(keep,repeat=2):
        right="".join("D" if ch=="U" else "U" for ch in end[::-1])
        for gap in product("DU",repeat=2*N-len(start)-len(right)):
            s=start+"".join(gap)+right
            if counts(s):
                candidates.add(s)
    best=max(counts(s) for s in candidates)
    assert best**2>cutoff1*cutoff2*R**(2*N)
    print("candidates",len(candidates),"maximum",best,"bits",(best-1).bit_length())
    for s in sorted(candidates):
        if counts(s)==best:
            print("maximizer",s)
    print("source",sha256(Path(__file__).read_bytes()).hexdigest())


if __name__=="__main__":
    solve()
