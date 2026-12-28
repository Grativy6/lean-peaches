"""Room A, 26 December 2026. Independent checks for #137, #139 and #141.
Study only the necessary conditions in ARGUMENT.md. Python 3.11+.
No source tree, third-party code or network required.
"""
from functools import cache
from itertools import combinations
from math import comb, gcd, isqrt, lcm

M = lcm(*range(1,101))
B = 6435
L = 720720
LABELS = set(range(17)) | {32}


def prime(p):
    return p >= 2 and all(p % i for i in range(2,isqrt(p)+1))


@cache
def count(n):
    return sum(comb(n,j) for j in range(17))


def residue_test():
    small = []
    for a in (1,2,3):
        for p in range(2,101):
            if not prime(p):
                continue
            assert M % 17 == M % 19 == 0 and any((a*p)%t for t in [17,19])
            v = p
            while v*p <= 100:
                v *= p
            assert M % v == 0
            for t in sorted(LABELS - {0}):
                if t % a == t % v == 0:
                    small.append((a,p,t))
    assert small == [(1,11,11),(1,13,13)]
    print('Possible small bases and labels (a,p,label)',small)
    assert all(M%t == 0 for t in LABELS if t)
    assert all(prime(p) for p in (11,13,127,8191))
    tests = {2179:[(121,11)],15887:[(169,13)],9907:[(127,1)],589753:[(8191,1),(8191,2)]}
    for q, cases in tests.items():
        assert prime(q) and q>16
        avoid = set()
        for v,t in cases:
            j,r = divmod(q-1,v)
            assert r == M%j == 0 and gcd(v,j) == 1
            b = v*(t*pow(v,-1,j)%j)
            assert b%v==0 and b%j == t%j
            avoid.add(pow(2,b,q))
            print('Exponent divisible by',v,'with label',t,'modulo',j,'needs',b,'modulo',q-1,
                  'and count',pow(2,b,q),'modulo',q)
        # All residues, via S_k(n+1)=S_k(n)+S_(k-1)(n).
        partial = [1]*17
        for n in range(q):
            assert partial[-1] not in avoid, (q,n)
            if n in (0,16,33,q//2,q-1):
                assert partial[-1] == count(n)%q
            for j in range(16,0,-1):
                partial[j] = (partial[j]+partial[j-1])%q
        assert partial == [1]*17
    assert all(comb(125,j)%25 == 0 for j in range(1,17))
    assert pow(2,20,25) == 1
    fine = {n%25 for n in range(125) if count(n)%25 == 4}
    coarse = {n%25 for n in range(25) if count(n)%5 == 4}
    assert fine == {2,6,10} and coarse == {2,6,10,14,23}
    print('Modulo 5',sorted(coarse),'and modulo 25',sorted(fine))
    return {r%5 for r in fine}


def seeds():
    roots = list(range(16))
    for k in range(5,38):
        span = 1 << k
        mod = 1 << (k-4)
        assert all(comb(span,j)%mod == 0 for j in range(1,17))
        roots = [x for r in roots for x in (r,r+span//2) if count(x)%mod==0]
        assert len(roots)==16 and {r%16 for r in roots}==set(range(16))
    return sorted(roots,key=lambda x:x%16)


def word(n,js,small):
    w=0
    for i,j in enumerate(js):
        x=n-j
        r=gcd(x,B) if small else x//(x&-x)
        w |= int(r%8 in (3,5)) << i
    return w


@cache
def options(f,upper):
    return [d for d in range(f,upper+1,f) if upper%d==0 and gcd(d,16*B)==f]


@cache
def gap(a,c,d):
    return gcd(c+1-d,count(d-1)-2**a)


@cache
def strip(g,base):
    while g and (x:=gcd(g,base))>1:
        g//=x
    return g


def factors(a,s,r):
    z=2**a-1
    for c in options(gcd(s,16)*gcd(r,B),L*z):
        for d in options(gcd(s+1,16)*gcd(r+1,B),1680*z):
            if gcd(c,d)==1:
                yield c,d


def price(misses,js):
    if 0 in misses:return []
    for n in range(len(js)+1):
        good=[]
        for pick in combinations(range(len(js)),n):
            mask=sum(1<<j for j in pick)
            if all(m & mask for m in misses):
                good.append([js[i] for i in pick])
        if good:return good


def test(a,roots,fine):
    excluded={1:127*8191,2:8191,3:1}[a]
    js=[-1,*range(0,17,2)] if a%2 else list(range(1,16,2))
    lamps=[word(x,js,False) for x in roots]
    wanted={1:{(1,1)},2:{(2,2),(10,2)},3:{(3,3),(3,6033)}}[a]
    prev=set()
    after=set()
    final=set()
    misses=set()
    unforced=0
    for r in range(B):
        w=word(r,js,True)
        possible=a!=2 or r%5 in fine
        for s,u in enumerate(lamps):
            delta=u^w
            for c,d in factors(a,s,r):
                g=gap(a,c,d)
                if not delta and g and strip(g,M)!=1:
                    prev.add((c,d,strip(g,M)))
                    if possible:after.add((c,d,strip(g,M)))
                if not possible:continue
                ok=not g or strip(g,M*excluded)!=1
                if not ok:continue
                unforced+=1
                if not delta:final.add((s,r,c,d))
                if (s,r) not in wanted or (c,d)!=(a,a+1):misses.add(delta)
    assert final=={(s,r,a,a+1) for s,r in wanted}
    assert all(strip(g,excluded)==1 for _,_,g in after)
    picks=price(misses,js)
    assert picks
    print('a',a,'nonstandard pairs and residual factors',sorted(prev))
    print('  after the small test',sorted(after),'final',sorted(final))
    print('  candidates before signs',unforced,'minimum subsets of shifts',len(picks),'first',picks[0])
    return js,misses


def compact(roots):
    for a in [1,2,3,32]:
        js = [1,3,5,7,9,11,13,15] if a%2==0 else [-1,0,6,8,10,12,14,16]
        words = [word(z, js, False) for z in roots]
        assert all((z-j)%(2**35) for z in roots for j in js)
        left=set()
        matches=0
        for r in range(B):
            if a==2 and r%5>2:
                continue
            test=word(r,js,True)
            for s,w in enumerate(words):
                if w!=test:
                    continue
                matches+=1
                if a==32:
                    if gcd(s,16)*gcd(r,B)==gcd(33,16*B) and gcd(s+1,16)*gcd(r+1,B)==gcd(34,16*B):
                        left.add((s,r))
                else:
                    for c,d in factors(a,s,r):
                        g=gap(a,c,d)
                        if g:
                            assert (M*{1:127*8191,2:8191,3:1}[a])%g==0
                        else:
                            left.add((s,r))
        assert left=={1:{(1,1)},2:{(2,2),(10,2)},3:{(3,3),(3,6033)},32:{(1,33)}}[a]
        print('Eight signs, multiplier',a,'passing (s,r) pairs',matches,'then',sorted(left))
    assert isqrt(720720*(2**32-1))==55636937


def test_readings(roots):
    rows=[roots[j] for j in (1,2,3,10)]
    masks=[x^y for x,y in combinations(rows,2)]
    def answer(n):
        return n%2, (n>>(1 if n%2 else 3))&1
    assert len({answer(x) for x in rows})==4
    def works(panel,need):
        mask=sum(1<<i for i in panel)
        return all((mask & d).bit_count()>=need for d in masks)
    good=[p for p in combinations(range(37),2) if works(p,1)]
    assert [p for p in good if p[1]<11]==[(0,10)] and len(good)==39
    assert sum(works(p,2) for p in combinations(range(37),3))==45
    print('Records',rows,'and adaptive replies',[answer(x) for x in rows])
    print('Fixed pairs',len(good),'and triples surviving one erasure',45)
    # A prefix can only improve as more positions become available.
    # Search up to position 20 and check the global binary lower bound.
    for need in range(1,4):
        best={}
        for k in range(1,7):
            for panel in combinations(range(20),k):
                w=panel[-1]+1
                if w not in best and works(panel,need):
                    best[w]=panel
        prices=[]
        costs=[]
        for w in range(1,21):
            available=[p for v,p in best.items() if v<=w]
            val=min(map(len,available)) if available else 0
            if not val:
                assert not works(range(w),need)
            costs.append(val)
            if not prices or prices[-1][1]!=val:
                prices.append((w,val))
        assert costs[-1]==(3*need+1)//2
        assert prices=={1:[(1,0),(4,3),(11,2)],2:[(1,0),(7,5),(8,4),(20,3)],
                        3:[(1,0),(11,6),(20,5)]}[need]
        print('Required disagreements',need,'first widths and prices, zero for impossible',prices)


if __name__=='__main__':
    fine=residue_test()
    roots=seeds()
    trials=[test(a,roots,fine) for a in (1,2,3)]
    assert trials[0][0]==trials[2][0]
    print('A shared set for odd multipliers',price(trials[0][1]|trials[2][1],trials[0][0]))
    compact(roots)
    test_readings(roots)
    print('PASS, necessary conditions only. No later hit obtained.')
