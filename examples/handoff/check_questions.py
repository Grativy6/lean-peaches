"""Compare the previous two real decoders using exact squared distances."""
from itertools import product, combinations
from fractions import Fraction
from math import comb

# Each position on an axis has one coordinate sqrt(weight) for each cut containing it.
CUTS=((0,), (1,), (2,), (0,1), (0,2), (1,2))
PORCH=(17,7,47,0,0,0)
DUST=(16,6,47,1,0,0)
TIE=(17,7,45,0,0,0)
RECEIVED=[22,64,17,54,7,47,71,797]


def sq(weights, w):
    return sum(t*sum(w[i] for i in block)**2 for t,block in zip(weights,CUTS))


def packet(weights,b):
    edges=[sq(weights,tuple(int(k==i)-int(k==j) for k in range(4))) for i,j in combinations(range(4),2)]
    return edges+[sq(weights,(1,1,-1,-1)),sq(weights,(1,7,-3,-5) if b else (1,2,-4,1))]


def main():
    if not __debug__:raise RuntimeError("Run with assertions enabled")
    import check_one_lie as porch
    import check_eight as dust

    def repair(y,bit):
        if bit:return dust.decode(y)
        return porch.repair(y,porch.H,porch.K)

    left,right=packet(PORCH,0),packet(DUST,1)
    assert left==[24,64,17,54,7,47,71,797]
    assert right==[22,64,17,54,7,47,73,797]
    assert repair(RECEIVED,0)==(0,left) and repair(RECEIVED,1)==(6,right)
    assert packet(TIE,0)==packet(TIE,1)==[24,62,17,52,7,45,69,765]
    print("Observed squares",RECEIVED)
    print("Porch repairs AB",left)
    print("Dust repairs P",right)
    print("Identical clean packets",packet(TIE,0))

    # Independent of the decoders. Check the exact metric of every allocation.
    allocations=[(a,b,c,8-a-b-c) for a in range(9) for b in range(9-a) for c in range(9-a-b)]
    same=0
    for a,b in combinations(allocations,2):
        w=tuple(i-j for i,j in zip(a,b))
        u,v=sq(PORCH,w),sq(DUST,w)
        assert u>0 and v>0
        assert u-v==-2*w[0]*w[1]
        assert (u==v)==(a[0]==b[0] or a[1]==b[1])
        same+=int(u==v)
    total=comb(len(allocations),2)
    assert (len(allocations),total,same,total-same)==(165,13530,4422,9108)
    print("165 allocations, 13530 unordered comparisons. Forced",same,"ambiguous",total-same)

    # One slot of either kind, clean packets, ties and collapsed geometries.
    tests=[0]*4
    for weights in [PORCH,DUST,TIE,(0,0,0,0,0,0),(1,2,3,4,5,6)]:
        for b in (0,1):
            truth=packet(weights,b)
            for n in (1,2,3):
                bits=(b,)*n
                cases=[(truth,bits)]
                for i in range(8):
                    for change in (17, -1, Fraction(13,17), 10**40):
                        v=truth.copy()
                        v[i]+=change
                        cases.append((v,bits))
                cases+=[(truth,bits[:i]+(1-b,)+bits[i+1:])for i in range(n)]
                for v,t in cases:
                    if n==1:
                        assert repair(v,t[0])[1][:6]==truth[:6]
                    if n==2:
                        u=repair(v,t[0])[1] if t[0]==t[1] else v
                        assert u==truth
                        if packet(weights,0)!=packet(weights,1):
                            assert (u==packet(weights,1))==bool(b)
                    if n==3:
                        guess=int(sum(t)>=2)
                        assert guess==b and repair(v,guess)[1]==truth
                    tests[n]+=1
    print("Packet trials at one, two, three bits",tests[1:])

    # Exhaust all tag assignments for the tie, even if tags depend on the geometry.
    for n in range(3):
        words=list(product(range(2),repeat=n))
        near=lambda a,b: sum(i!=j for i,j in zip(a,b))<=1
        assert all(any(near(x,t) and near(y,t) for t in words) for x,y in product(words,repeat=2))
    print("Every pair of tags of length at most two has a common one-flip reading.")


if __name__=="__main__":
    main()
