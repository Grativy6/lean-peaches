"""Joint fixed-layout price certificate. Python 3.11+, standard library.
All decisions use integer or rational bounds. Floats are for display only.
Read README.md for the reduction from arbitrary finite layouts.
"""
from fractions import Fraction as Q
from itertools import combinations, product
from math import factorial

if not __debug__:
    raise RuntimeError("Run without -O so all certificate checks execute.")

T = Q("54.54571881418")
TOP = Q("54.54571881420")
LOW, HIGH = Q(".28"), Q(".40")
S = 10**26


def floor(x):
    t = S*x
    return Q(t.numerator//t.denominator, S)


class I:
    """Closed outward rounded interval with a rational grid."""
    def __init__(self, lo, hi=None):
        if isinstance(lo, I):
            assert hi is None
            self.lo, self.hi = lo.lo, lo.hi
            return
        if hi is None:
            hi = lo
        self.lo, self.hi = floor(Q(lo)), -floor(-Q(hi))
        assert self.lo <= self.hi

    def __add__(self, y):
        y = I(y)
        return I(self.lo+y.lo, self.hi+y.hi)

    __radd__ = __add__

    def __neg__(self):
        return I(-self.hi, -self.lo)

    def __sub__(self, y):
        return self+-I(y)

    def __rsub__(self, y):
        return I(y)+-self

    def __mul__(self, y):
        y = I(y)
        p = [x*z for x in (self.lo, self.hi) for z in (y.lo, y.hi)]
        return I(min(p), max(p))

    __rmul__ = __mul__

    def inv(self):
        assert self.lo*self.hi > 0
        return I(1/self.hi, 1/self.lo)

    def __truediv__(self, y):
        return self*I(y).inv()

    def __rtruediv__(self, y):
        return I(y)*self.inv()

    def abs(self):
        assert self.lo*self.hi > 0
        return self if self.lo > 0 else -self


def atan_inv(n):
    # Alternating bounds for arctan(1/n).
    def term(j):
        return Q((-1)**j, (2*j+1)*n**(2*j+1))
    low = sum(map(term, range(24)))
    return I(low, low+term(24))


PI = 16*atan_inv(5) - 4*atan_inv(239)
assert Q("3.14159265358979323846") < PI.lo < PI.hi < Q("3.14159265358979323847")


def trig(turn):
    """Sine and cosine of 2 pi times a rational turn. Degree 64 Taylor."""
    x = 2*PI*turn
    assert 0 < x.lo and x.hi < 7
    sin, cos, term = I(0), I(1), I(1)
    for n in range(1,65):
        term = term*x/n
        if n % 2:
            sin += term*(-1)**(n//2)
        else:
            cos += term*(-1)**(n//2)
    tail = Q(7**65, factorial(65))
    rem = I(-tail, tail)
    return sin+rem, cos+rem


def basic_checks():
    # Six useful probes only. Jensen's cost bound decreases to 6, then increases.
    def price(n):
        return Q(4*n**3, (n-2)**2)
    assert price(5)>T and price(6)==54 and price(7)>T
    for e in [LOW,HIGH]:
        assert 1/e**2+Q(125)/(2-e)**2>T
    assert 2*(Q(1,2)-LOW)<Q(1,2)
    # An extra probe has error greater than 1.35. Bound any circuit containing it.
    q = Q("1.35")
    assert (T-54)*q*q < 1
    a,b = q+LOW,2*LOW
    assert 4*a*b > (4-a-b)**2
    print("Counts, individual errors and weak probes checked.")


# Suggested rational support points only. Nothing about optimality of the
# search that produced them is assumed. Last error is fixed by the sum.
DATA = [
    ((0,1,2,3), (-1,), ".32841049100147 .35934722901748 .35934722901748 .32841049100147 .31224227998105 2.44279300099803 160.48761911632383"),
    ((0,1,2,3), (1,), ".32690598993397 .31317310815563 .31317310815563 .32690598993397 .35992090191040 2.58422236906185 110.8507591721694"),
    ((0,1,2,4), (-1,), ".31029130799588 .32432057413427 .35645356776015 .36197059209827 .33164816906307 2.59549335768594 165.58186264599613"),
    ((0,1,3,4), (-1,-1), ".31727915135737 .34286930390279 .36756050345596 .34286930390279 .31727915135737 6.07056194463403 399.2085355959818"),
    ((0,1,3,4), (-1,1), ".35578152880993 .35578152880993 .33524506940718 .30897340178289 .30897340178289 10.61433618535421 563.4243817805701")
]


def triples(K):
    return [i for i in K if i+3 in K]


def check_cases():
    # Relabel the six useful probes cyclically or reverse their order.
    # Each diametric-index separation has two possible sides of half a turn.
    required = {(K,s) for K in combinations(range(6),4)
                for s in product((-1,1),repeat=len(triples(K)))}
    seen = set()
    for K, signs, _ in DATA:
        sides = dict(zip(triples(K), signs, strict=True))
        for start,step in product(range(6),(-1,1)):
            def new(i):
                return (start+step*i)%6
            subset = tuple(sorted(map(new,K)))
            record = {}
            for i,sign in sides.items():
                at = new(i if step==1 else i+3)
                record[at%3] = sign if at<3 else -sign
            seen.add((subset,tuple(record[i] for i in triples(subset))))
    assert seen == required
    print(len(required), "labelled cases covered by",len(DATA),"representatives.")

def support(K, signs, numbers):
    *E, lam, M = map(Q,numbers.split())
    E.append(2-sum(E))
    assert all(LOW<e<HIGH for e in E) and lam>0
    g = [Q(1,2)-(E[j]+E[(j+1)%6])/2 for j in range(6)]
    assert sum(g)==1 and min(g)>0
    for i,s in zip(triples(K),signs,strict=True):
        assert s*(sum(g[i:i+3])-Q(1,2))>0
    # Value A_i and derivative b of the chord sum at the support point.
    A = [I(e) if i in K else I(0) for i,e in enumerate(E)]
    cot = {}
    for i,j in combinations(K,2):
        sine,cos = trig(sum(g[i:j]))
        A[i] /= sine.abs()
        A[j] /= sine.abs()
        cot[i,j] = cos/sine
    b = [I(0) for _ in E]
    for i,j in combinations(K,2):
        slope = -2*PI*cot[i,j]*(A[i]+A[j])
        for k in range(i,j):
            b[k] += slope
    # Add nonpositive multiples of the six packing residuals to the
    # objective with nonnegative multipliers. The gap terms cancel.
    assert all(M >= x.hi for x in b)
    bound = sum(A)+lam*(sum(1/e**2 for e in E)-T)
    for i,e in enumerate(E):
        lin = A[i]/e-2*lam/(e**3)+M-(b[i]+b[i-1])/2
        quad = 3*lam/HIGH**4-A[i]/(2*LOW**2)
        assert quad.lo>0
        bound -= lin*lin/(4*quad)
    assert bound.lo > 4,(K,signs,bound.lo)
    print("Subset",K,signs,"chord sum minus four >",float(floor(bound.lo-4)-Q(1,S)))


def witness():
    # Positive positions a,b,c in turns and their negatives.
    # E gives the tangent radii. Actual errors are slightly smaller.
    a0 = Q(".35934722901755")
    c0 = Q(".31224227998099")
    b0 = 1-a0-c0
    delta = Q("0.0000000000000001")
    ea,eb,ec = (s-delta for s in (a0,b0,c0))
    a = Q(1,4)-a0/2
    c = Q(1,4)+c0/2
    b = a+c-Q(1,4)
    assert 0<a<b<c<Q(1,2)
    points = [-c,-b,-a,a,b,c]
    errors = [ec,eb,ea,ea,eb,ec]
    radii = [(1-2*e)/4 for e in errors]
    for i in range(6):
        assert (points[i]-points[i-1])%1 < radii[i-1]+radii[i]
    sa,ca=trig(2*a)
    sb,cb=trig(2*b)
    assert min(sa.lo,sb.lo)>0
    margin = ca-cb-ea/sa-eb/sb
    assert margin.lo>0
    cost = sum(1/e**2 for e in errors)
    assert T<cost<TOP, cost
    print("Constructive margin above zero",float(margin.lo))
    print("Degrees",*[float(z*360) for z in points])
    print("Total",float(cost))
    print("Joint infimum between",float(T),"and",float(TOP))


if __name__ == "__main__":
    basic_checks()
    check_cases()
    for args in DATA:
        support(*args)
    witness()
