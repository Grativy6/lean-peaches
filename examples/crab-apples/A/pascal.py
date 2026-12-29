"""The short lists are hypotheses until both the lower and upper tests pass."""
from functools import cache
from math import comb,gcd,isqrt

# The worked seven tests at row 118, then the two families of Obstruction.lean.
small=[[1,59],[2,1],[59,2,13],[59,9,2],[59,27,4],[59,27,48]]
anchors=[[1,20],[1,4,82],[1,10,82]]
panels={(118,3):small,(118,4):small+[[59,27,48,6]],
 (820,3):anchors+[[2,20,287],[2,20,82],[4,82,130],[4,40,82],[10,260,410],
 [4,15,410],[15,82,260],[7,20,287],[4,15,82],[20,344,410],[15,260,328],
 [4,15,41],[7,20,82],[10,36,410],[15,260,410]],
 (820,4):anchors+[[4,10,78,410],[2,4,10,287],[2,4,15,82],[4,40,82,344],
 [2,4,15,287],[7,10,260,410],[20,91,344,410]]}
expected={(118,3):[sorted([2,3,13,23,59,p])for p in [37,97,101,103,107,109,113]],
 (118,4):[[2,3,13,23,59,113]],(820,3):[[2,5,7,41,43,p]for p in [269,271,809,811]],
 (820,4):[[2,3,5,7,13,41,43,163,409]]}


@cache
def primes(n):
    return [p for p in range(2,n+1)if all(p%d for d in range(2,isqrt(p)+1))]


def cases(i):
    if i==69:
        return [(s,p,u)for s in range(1,24)for p in primes(43)if s<p for u in [0,1,*primes(43)]]
    if i==72:
        return [(p,d,g)for p in primes(41)for d in range(p)for g in [*(p*t for t in range(12)),p+1]]
    n={70:118,71:820}[i]
    out=[]
    for k in (3,4):
        out.append((0,k,*flatten(panels[n,k])))
        for candidate in expected[n,k]:
            for roster in (candidate,candidate[1:]):
                out.extend((1,k,p,*roster)for p in primes(n))
    return out


def flatten(family):
    return [len(family)]+[x for col in family for x in (len(col),*col)]


@cache
def row(n):
    return [comb(n,i)for i in range(1,n)]


@cache
def columns(n,p):
    return {j for j,c in enumerate(row(n))if c%p==0}


def minimum(family):
    answers=set()
    def walk(chosen):
        if answers and len(chosen)>len(next(iter(answers))):return
        pending=[s for s in family if not chosen.intersection(s)]
        if not pending:
            if answers and len(chosen)<len(next(iter(answers))):answers.clear()
            answers.add(tuple(sorted(chosen)))
            return
        for p in min(pending,key=len):
            walk(chosen|{p})
    walk(set())
    return sorted(answers)


def support(n,group):
    g=gcd(*(comb(n,i) for i in group))
    assert g>1
    return [p for p in primes(n)if g%p==0]


@cache
def labels(n,roster):
    return [sum(1<<i for i,p in enumerate(roster)if j in columns(n,p))for j in range(n-1)]


def solve(i,q):
    if i==69:
        s,p,u=q
        n=p+s-1
        if gcd(p*u,comb(n,s-1))!=1:return [0]
        reply=[1]
        for menu,tags in [([1,3,6,12,18,28],[0,0,1,2,3,4]),([1,2,6,12,18,28],[0,0,0,1,2,3])]:
            j=next(j for j,m in enumerate(menu)if m>=s)
            assert menu[j]<n
            reply.extend([menu[j],gcd(p*u,comb(n,menu[j])),tags[j]])
        return reply
    if i==72:
        p,d,g=q
        n=p+d
        at=lambda j:gcd(g,comb(n,j))
        first=next((j for j in range(1,n)if at(j)%p==0),-1)
        a,b=at(d),at(d+1)
        return [first,a,b,b//gcd(a,b)]
    n={70:118,71:820}[i]
    k=q[1]
    if q[0]==0:
        assert list(q[2:])==flatten(panels[n,k])
        family=[support(n,g)for g in panels[n,k]]
        result=minimum(family)
        assert result==sorted(map(tuple,expected[n,k]))
        return flatten(family)+flatten(result)
    p,roster=q[2],q[3:]
    masks=labels(n,roster)
    options={masks[j]for j in columns(n,p)}
    reachable={(1<<len(roster))-1}
    for _ in range(k):
        reachable={x&y for x in reachable for y in options}
        if 0 in reachable:break
    return [len(columns(n,p)),int(0 in reachable)]


def inspect(i,rows):
    t=dict(rows)
    if i==69:
        for start,size in [(1,5),(4,4)]:
            decoded={}
            for (s,p,u),a in rows:
                if not a[0]:continue
                _,reading,tag=a[start:start+3]
                assert decoded.setdefault((reading,tag),p)==p
            assert len({p for (v,j),p in decoded.items()if v==1})==size
            assert len({j for v,j in decoded})==size
        assert t[1,7,11][1:3]==[1,7] and t[8,11,7][1:3]==[12,7]
        return "Reading 1 alone hides five targets on the greedy plan, four after the swap. The displayed tags distinguish every eligible case. The return width drops from three bits to two."
    if i==72:
        for (p,d,g),(first,a,b,r)in rows:
            if d==p-1:assert first==-1
            else:
                assert r==gcd(p,g)
                assert first==(d+1 if g%p==0 else -1)
        assert t[7,5,77][0]==6 and t[7,6,77][0]==-1
        return "At prime 7 and test 77, row 12 first shows 7 at column 6. Row 13 never shows it. Every shorter gap returns gcd(g,p) from the two neighboring readings, including g = 0."
    n={70:118,71:820}[i]
    for k in (3,4):
        for r in expected[n,k]:
            assert all(t[1,k,p,*r][-1]==0 for p in primes(n))
            assert any(t[1,k,p,*r[1:]][-1] for p in primes(n))
    if i==70:
        assert support(118,[59,27,48,6])==[113]
        assert t[1,4,113,*expected[n,4][0]][-1]==0
        assert solve(i,(1,4,113,*expected[n,3][0]))[-1]==1
        return "At row 118 the price stays six. Seven shortest lists work at budget three. Adding the option of a fourth column leaves just the one with 113."
    assert not any(set(x)<=set(y)for x in expected[n,3]for y in expected[n,4])
    return "Every shortest three-column solution uses one of 269, 271, 809, 811. The unique nine-prime solution for four columns omits all four. No shortest list grows by inclusion here."
