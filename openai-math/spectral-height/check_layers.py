"""Exact arithmetic controls for the two-layer chapter. Python 3.10+, no dependencies.

Use a reduced integer presentation for the two coefficients at a slot.
The note proves why unit multiples and one absorbable column can be removed.
These calculations take place after reducing the period-ring problem.
"""
from itertools import combinations, product
from math import gcd


def vp(v, p):
    if not v:
        raise ValueError("zero determinant ideal, increase precision")
    n = 0
    while v % p == 0:
        n += 1
        v //= p
    return n


def mul(a,b,M):
    return (a[0]*b[0] % M, (a[1]*b[0]+a[0]*b[1]) % M)


def generators(p, slots, counts, j):
    # The earlier-kernel product modulo z^2 and p^precision.
    # v_p of the reference determinant is <= 4*j.
    M = p ** (4*j + 4)
    a = (1,0)
    for i in range(j):
        exponent = p ** (slots[j]-slots[i])
        factor = ((p-pow(p,exponent,M)) % M,
                  (exponent*pow(p,exponent-1,M)) % M)
        for _ in range(counts[i]):
            a = mul(a,factor,M)
    return a


def pivots(p, a, b):
    # Columns for a, za, b, zb. First image by gcd; determinant ideal
    # by all two-column minors. The quotient gives the kernel image.
    cols = [a,(0,a[0]),b,(0,b[0])]
    first = vp(gcd(*(x for x,_ in cols)),p)
    area = gcd(*(x*w-y*v for (x,y),(v,w) in combinations(cols,2)))
    return first, vp(area,p)-first


def integer_sum(p,slots,counts,delta):
    total=0
    for j,h in enumerate(counts):
        if not h:
            continue
        a = generators(p,slots,counts,j)
        x,y = pivots(p,a,delta if j == len(slots)-1 else (0,0))
        total += (x+(y if h==2 else 0))*p**(slots[-1]-slots[j])
    return total


def contact(p,slots,counts):
    return sum(counts[i]*counts[j]*p**(slots[-1]-slots[j])
               for i,j in combinations(range(len(slots)),2))


def comparison(p, slots, mode):
    k=len(slots)-1
    m=2*k
    if mode=="whole":
        # Vertical instead of negative slope at p=2, k=1.
        if p==2 and k==1:
            delta=(1,0)
        else:
            x=p**(m-2-(p==2))
            delta=(-2*x,0)
    else:
        # Effective final jet after absorbing p^m*w and removing a unit.
        delta=(0,p**(m-1))
    table={}
    for h in product(range(3),repeat=k+1):
        fixed=integer_sum(p,slots,h,(0,0))
        other=integer_sum(p,slots,h,delta)
        assert fixed==contact(p,slots,h)
        r=sum(h[:-1])
        loss = (h[-1]*max(0,r-(m-2)) if mode=="whole"
                else int(h[-1]==2 and r==m))
        assert fixed-other==loss
        table[h]=(fixed,other)
    keep = (0,2) if mode=="whole" else (0,1,2)
    changes=[h for h in product(keep,repeat=k+1) if table[h][0]!=table[h][1]]
    assert changes==[(2,)*(k+1)]
    return table


def root_checks():
    p=17
    f=lambda x:x*x+272*x-18
    assert 272%2==0 and (-18)%4==2
    def lift(fun,x,n):
        assert fun(x)%p==0
        for i in range(1,n):
            good=[x+t*p**i for t in range(p) if fun(x+t*p**i)%p**(i+1)==0]
            assert len(good)==1
            x=good[0]
        return x
    a,b=lift(f,-1,12),lift(f,18,12)
    assert (a+1)%p**2==0 and (b-1)%p**2==p
    g=lambda t:((-1+p*t)**p-a)//p**2
    t=lift(g,-g(0)%p,10)
    assert (pow(-1+p*t,p,p**12)-a)%p**12==0
    assert all((1+t*p)**p%p**2 != b%p**2 for t in range(p))
    print("Quadratic branches lifted through 17^12. First branch has a local 17th root.")
    print("Second branch has no local integer 17th root even modulo 17^2.")


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    root_checks()
    # First act: old t=306 with the old last alternative. Only slots 0 and 2.
    a=generators(17,[0,2],(2,2),1)
    assert tuple(sum(pivots(17,a,(s*17-306,0))) for s in [1,-1])==(4,2)
    print("Old pair of slots 0 and 2, now two layers: 4 vs 2")
    for mode in ("whole","last"):
        rows=comparison(17,[0,1,2],mode)
        print(mode,"at 17")
        for levels in [(2,2,0),(2,0,2),(0,2,2),(2,2,1),(2,1,2),(1,2,2),(2,2,2)]:
            print(*levels,"->",*rows[levels])
    count=0
    for p in [2,3,5,7,17,137]:
        for k in range(1,6):
            for slots in (list(range(k+1)),[i*i-3 for i in range(k+1)]):
                for mode in ["whole","last"]:
                    count+=len(comparison(p,slots,mode))
    print(count,"paired profiles across 120 parameter lists, including partial profiles.")
    print("The lifted case checks the reduced column, conditional on the algebra in the note.")


if __name__=="__main__":
    main()
