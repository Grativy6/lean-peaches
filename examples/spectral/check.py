"""Check the integer arithmetic of the last-sign construction, not A_inf."""
from itertools import combinations
from math import gcd

def marks(p,k,sign):
    x = p**(k-1)
    return [x+(i+1)*p**k for i in range(k)] + [sign*x]


def coefficient(p, slots, active, sign):
    """D times p^max(slots)/log(p), using a gcd for the final ideal."""
    k = len(slots)-1
    slopes = marks(p,k,sign)
    x = p**(k-1)
    d = 0
    for r, i in enumerate(active):
        # For earlier slots the difference is divisible by p^k.
        # For the last, use the exact change relative to the common lift.
        residual = slopes[i]-x
        g = gcd(p**r, residual)
        v = 0
        while g % p == 0:
            g //= p
            v += 1
        assert g == 1
        d += v * p**(slots[-1] - slots[i])
    return d


def check(p, slots):
    k = len(slots)-1
    a,b = marks(p,k,1),marks(p,k,-1)
    assert list(map(abs,a)) == list(map(abs,b))
    assert len(set(a)) == len(set(b)) == k+1
    amounts = {}
    for mask in range(1 << (k+1)):
        active = [i for i in range(k+1) if mask >> i & 1]
        contact = sum(p**(slots[-1]-slots[j]) for i,j in combinations(active,2))
        positive,negative = [coefficient(p,slots,active,s) for s in [1,-1]]
        assert positive == contact
        assert negative == contact - int(len(active)==k+1 and p!=2)
        amounts[mask] = (positive,negative)
    full = (1 << (k+1))-1
    for mask in amounts:
        for i,j in combinations([i for i in range(k+1) if not mask >> i & 1],2):
            for s in range(2):
                delta = (amounts[mask | (1<<i) | (1<<j)][s] - amounts[mask | (1<<i)][s]
                         - amounts[mask | (1<<j)][s] + amounts[mask][s])
                assert 0 <= delta <= p**(slots[-1]-slots[j])
    if p!=2:
        assert amounts[full][0]-amounts[full][1] == 1
    return amounts


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Use normal Python with assertions enabled")
    assert check(17,[0,1,2]) == {0:(0,0),1:(0,0),2:(0,0),3:(17,17),
                                4:(0,0),5:(1,1),6:(1,1),7:(19,18)}
    total=0
    for prime in [2,3,5,7,11,17,137]:
        for k in range(1,11):
            for powers in [list(range(k+1)), [i*i-2 for i in range(k+1)]]:
                total += len(check(prime,powers))
    print(total, "subset pairs passed across 140 lists, including the p = 2 control")
