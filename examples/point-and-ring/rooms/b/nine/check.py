"""Independent exact arithmetic for the clock in Porch proposal #8.
No downloaded program is run. Entries are pairs a,b for a+b*sqrt(3).
"""
from fractions import Fraction as Q
from math import cos, sin, sqrt, pi


def require(test, context):
    if not test:
        raise ArithmeticError(context)


def n(a, b=0):
    return Q(a), Q(b)


def add(p, q):
    return p[0]+q[0], p[1]+q[1]


def neg(p):
    return -p[0], -p[1]


def times(p, q):
    a, b = p
    c, d = q
    return a*c+3*b*d, a*d+b*c


def inverse(p):
    a, b = p
    return a/(a*a-3*b*b), -b/(a*a-3*b*b)


def sign(p):
    a, b = p
    if a < 0:
        return -sign(neg(p))
    if b >= 0:
        return int(a+b>0)
    return 1 if a*a>3*b*b else -1


def mag(p):
    return neg(p) if sign(p)<0 else p


def total(xs):
    a = n(0)
    for x in xs:
        a = add(a, x)
    return a


def dot(xs, ys):
    return total(times(x, y) for x, y in zip(xs, ys, strict=True))


def invert(M):
    size = len(M)
    mat = [row+[n(int(i==j)) for j in range(size)] for i, row in enumerate(M)]
    for j in range(size):
        idx = next(i for i in range(j, size) if mat[i][j] != n(0))
        mat[j], mat[idx] = mat[idx], mat[j]
        inv = inverse(mat[j][j])
        mat[j] = [times(inv, v) for v in mat[j]]
        for i in range(size):
            if i == j:
                continue
            scale = neg(mat[i][j])
            mat[i] = [add(x, times(scale, y)) for x, y in zip(mat[i], mat[j])]
    return [row[size:] for row in mat]


def c(j):
    a = [n(2), n(0, 1), n(1), n(0), n(-1), n(0, -1)]
    return times(n(Q(1, 2)), (a+[neg(x) for x in a])[j % 12])


def s(j):
    return c(3-j)


def basis(j):
    return [n(1)]+[v(m*j) for m in range(1, 5) for v in (c, s)]


observed = (0, 2, 4, 6, 8, 10, 1, 5, 9)
missing = (3, 7, 11)


def cardinal(target, inv):
    return [dot(basis(target), col) for col in zip(*inv)]


def audit_points():
    matrix = [basis(j) for j in observed]
    inv = invert(matrix)
    for i, j in enumerate(observed):
        require(cardinal(j, inv) == [n(int(i==k)) for k in range(9)], j)
    for j in missing:
        weights = cardinal(j, inv)
        for i, w in zip(observed, weights):
            rhs = times(n(-1 if (i-j)%2==0 else 1), add(n(1),times(n(2),c(i-j))))
            require(times(n(3),w) == rhs, (i,j,w))
        require(times(n(3),total(map(mag,weights[:6]))) == n(2,4), j)
        require(times(n(3),total(map(mag,weights[6:]))) == n(5), j)
        # Interpolate the sine and cosine fifth waves directly.
        for v in (c,s):
            interp = dot(weights,[v(5*i) for i in observed])
            require(add(v(5*j),neg(interp)) == times(n(4),v(5*j)), j)
    for i in observed+(3,):
        d4 = times(s(3*i), add(n(1),times(n(-2),s(i))))
        d5 = times(s(3*i), add(s(i),neg(c(2*i))))
        require(d4 == n({9:3, 3:1}.get(i,0)), i)
        require(d5 == n(-2 if i==3 else 0), i)
    print("Exact interpolation over Q(sqrt(3)) passed for the 9 observed rows, 3 missing rows and both examples.")


def sign_interpolant(center, gap_mid, offsets, subset):
    # Each cardinal function changes sign at every *other* sample.
    # Compute the signs by counting nodes, without using Porch's sign list.
    matrix = [basis(j) for j in offsets]
    inv = invert(matrix)
    signs = []
    for i in offsets:
        direction = 1
        for m in offsets:
            if m != i and (gap_mid-m)*(i-m)<0:
                direction = -direction
        signs.append(n(direction if (i+center)%12 in subset else 0))
    return [times(n(3),dot(row,signs)) for row in inv]


def gaps():
    broad = [-6,-5,-3,-2,-1,1,2,3,5]
    narrow = [-5,-4,-3,-1,0,1,3,4,5]
    require({(i+3)%12 for i in broad} == set(observed), "broad indexing")
    require({(i+1)%12 for i in narrow} == set(observed), "narrow indexing")
    old = sign_interpolant(3,0,broad,observed[:6])
    new = sign_interpolant(3,0,broad,observed[6:])
    small = sign_interpolant(1,Q(1,2),narrow,observed)
    require(old == [n(1),n(0,2),n(0),n(-1,1),n(0),n(1),n(0),n(1,1),n(0)], old)
    require(new == [n(0),n(0),n(0),n(2),n(0),n(1),n(0),n(2),n(0)], new)
    require(small == [n(0),n(0),n(-2),n(1),n(-1),n(1),n(1),n(1),n(1,2)], small)
    require(all(sign(x)>=0 for x in old+new), "coefficient signs")
    require(sign(add(total(old+new),neg(total(map(mag,small)))))>0, "strict gap")
    print("Wide and narrow gap sign interpolants reconstructed exactly from cardinal zeros.")


def analytic_examples():
    k=(7+4*sqrt(3))/3
    regular=(1+2*sum(1/cos(m*pi/9) for m in range(1,5)))/9
    print("Noise multipliers", k, regular)
    print("Uniform-spend strict budget thresholds at unit h and U")
    for a in (0,0.01,0.05):
        print("fifth amplitude", a, "retained",36*(k/(1-8*a))**2,
              "regular",36*(regular/(1-4*a))**2)
    # Direct test of two nonnegative curves sharing exact readings at A=1/8.
    def pair(t):
        u=t-pi/2
        top=1+(cos(5*u)-1+25*(1-cos(u)))/8
        bottom=top-sin(3*t)*(cos(2*t)-sin(t))/2
        return top, bottom
    for i in observed:
        top,bottom=pair(i*pi/6)
        require(abs(top-bottom)<1e-13, i)
    for j in range(720):
        top,bottom=pair(j*pi/360)
        require(top>=1-1e-13 and bottom>=-1e-13,j)
    require(pair(pi/2) == (1,0), "contact")
    print("One-eighth example matched all 9 noiseless readings. Values at 3 o'clock", pair(pi/2))


if __name__ == "__main__":
    audit_points()
    gaps()
    analytic_examples()
