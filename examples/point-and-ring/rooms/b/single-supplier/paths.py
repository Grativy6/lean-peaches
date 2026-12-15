"""A cell is the interval from i through j+1 (zero-based), i <= j.
z[j] is the old ambiguous prefix in that row. t[j] is the length of
its new overflow prefix after the optional minima have been encoded.
"""
from math import comb


def check_shape(z):
    for j, stop in enumerate(z):
        if not (0 <= stop <= j+1 and (not j or z[j-1] <= stop)):
            raise ValueError("bad shape")


def weights(z, colors, force=True):
    """Suffix counts. Force each minimal mark unless ranking plain shapes."""
    check_shape(z)
    results = [[1]*(len(z)+1)]
    for j in reversed(range(len(z))):
        prev, end = z[j-1] if j else 0, z[j]
        below = results[-1]
        row = [0]*(end+1)
        running = 0
        # A jump creates one minimal ambiguous cell, which must be marked.
        for t in range(end - int(force and prev < end), -1, -1):
            running += below[t]*(colors if prev <= t < end else 1)
            row[t] = running
        results.append(row)
    return list(reversed(results))


def count(z, c):
    return weights(z, c)[0][0]


def catalan(n):
    return comb(2*n, n)//(n+1)


def uniform(d, c):
    """Independent first-connected-block count at the full shape."""
    values = [1]
    costs = [c*catalan(i) for i in range(d)]
    for i in range(d):
        values.append(sum(costs[j]*values[i-j] for j in range(i+1)))
    return values[-1]


def word(z):
    check_shape(z)
    out, old = [], 0
    for stop in z:
        out.append("U"*(stop-old)+"D")
        old = stop
    return "".join(out)+"U"*(len(z)-old)


def shape(w):
    used = 0
    out = []
    for ch in w:
        if ch=="D":
            out.append(used)
        elif ch=="U":
            used+=1
        else:
            raise ValueError("not a path")
    if used != len(out):
        raise ValueError("unequal counts")
    check_shape(out)
    return tuple(out)


def up(f):
    """Rows (x0, sqrt(c)*x1, sqrt(c)*x2, ...) stored with scales removed."""
    return (f[0],)+tuple(a+b for a,b in zip(f, f[1:]+(0,)))


def down(f, c):
    if len(f)==1:
        return f
    return (f[0]+c*f[1],)+tuple(a+b for a,b in zip(f[1:], f[2:]+(0,)))


def kill_zero(f):
    return (0,)+f[1:]


def norm2(f, c):
    return f[0]**2+c*sum(x*x for x in f[1:])


def walk(w, c):
    f = (1,)
    for j,ch in enumerate(w):
        if ch=="D":
            if j and w[j-1]=="U":
                f = kill_zero(f)
            f = down(f,c)
        else:
            f = up(f)
    return f[0]


def all_shapes(d, z=()):
    if len(z)==d:
        yield z
        return
    for stop in range(z[-1] if z else 0, len(z)+2):
        yield from all_shapes(d, z+(stop,))
