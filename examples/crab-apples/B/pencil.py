"""Integer products for the local interpolation index. See DISKS.md."""
from functools import cache, lru_cache
from math import comb


def order(x):
    assert x
    return (x & -x).bit_length() - 1


@cache
def candidates(a, d):
    # j=0 costs d-ord(a). Exterior term j costs at least j+1.
    z = d - order(a)
    return z, [(j, d - order(a-j)) for j in range(1, z)
               if j != a and j + d - order(a-j) <= z]


def multiply(poly, x, y):
    return [x*b + y*a for a,b in zip([0]+poly, poly+[0])]


def product(k, a, d, weights, ceiling=16):
    # Keep the pole at a separately. Other interior samples contribute
    # only to the final sample count. All exterior denominators are units.
    while True:
        den, num = [1], [weights[a] if a < len(weights) else 0]
        for j, w in enumerate(weights[:ceiling]):
            if (a-j) % (1 << d) == 0:
                continue
            r = order(a-j)
            x, y = (a-j) >> r, 1 << (d-r)
            if j+d-r >= ceiling:
                continue
            num = multiply(num, x, y)
            for m, v in enumerate(den):
                num[m+1] += w*y*v
            den = multiply(den, x, y)
        mu = min((order(v) for v in num if v), default=ceiling)
        if mu < ceiling:
            return max(i for i,v in enumerate(num) if (v >> mu) & 1)
        if ceiling >= len(weights):
            raise ArithmeticError(("increase precision",k,a,d,ceiling))
        ceiling = min(len(weights),2*ceiling)


def make(k, precision=64):
    weights = [(-2)**j * comb(k,j) for j in range(precision)]
    costs = [order(w) if w else precision for w in weights]

    def index(a, d):
        assert 0 <= a < 1 << d and d < precision
        if a == 0:
            return 0
        low, other = candidates(a,d)
        odd = True
        for j,y in other:
            price = costs[j]+y
            if price < low:
                low, odd = price, True
            elif price == low:
                odd = not odd
        if a < precision and costs[a] < low:
            return 0
        if odd:
            return 1
        return product(k,a,d,weights)
    return index


@lru_cache(maxsize=8192)
def losses(k):
    index = make(k)
    lost = []
    def visit(a,d,m):
        if m < 2:
            assert m >= 0
            return
        h = 1 << d
        l = (k-a) // (2*h) + index(a,d+1)
        r = (k-a-h) // (2*h) + index(a+h,d+1)
        assert l+r <= m, (k,a,d,l,r,m)
        if m > l+r:
            lost.append((a,d,m-l-r))
        visit(a,d+1,l)
        visit(a+h,d+1,r)
    visit(0,0,k)
    return tuple(lost)


def gap(k):
    return sum(c for _,_,c in losses(k))
