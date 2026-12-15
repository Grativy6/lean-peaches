"""Count verdict patterns for up to two named contributor withdrawals.
The roster is known. Every nonempty log uses intervals of n links.
See count.md for the recurrence. All arithmetic is integral.
"""
from itertools import accumulate
from math import comb
from operator import add


def totals(n, m, shared=True):
    """Yield one exact count for each chain length from 1 through n.
    Counts exclude the empty log. Only the current row layer is stored.
    """
    if n < 1 or m < 3:
        raise ValueError("use at least one link and at least three possible contributors")
    # F[b][c][a] is the sum over all predecessor rows with cutoffs <= b,c,a.
    # Only cells with b <= c <= a are used. Descending order keeps the old
    # layer available until its last use, even for the diagonal corrections.
    f = [[[1]]]
    for j in range(1, n+1):
        for b in range(j):
            slab = f[b]
            for c in range(b, j):
                slab[c].append(slab[c][-1])
            slab.append([0]*j + [slab[-1][-1]])
        f.append([None]*j + [[0]*j + [f[-1][-1][-1]]])
        for b in range(j, -1, -1):
            fbb = f[b][b]
            third = fbb[b]
            offset = comb(m-1, 2)*third
            # W(b,c,a) = F(b,c,a) + H(a)
            h = [0]*b + [(m-2)*v+offset for v in fbb[b:]]
            for c in range(j, b, -1):
                row = f[b][c]
                base = row[c]+h[c]
                for a in range(c+1, j+1):
                    row[a] += h[a]+base
                row[c] = base
                if not shared:
                    row[c] -= f[b][c-1][c-1]+h[c-1]
            extra = (m-1)*third
            if shared or b == 0:
                for a in range(b+1, j+1):
                    fbb[a] += extra
            else:
                prev = f[b-1][b-1]
                extra -= (m-1)*prev[b-1]
                for a in range(b+1, j+1):
                    fbb[a] += extra-prev[a]
                fbb[b] -= prev[b]
        # First sum by a, then by c within each b. Only then sum by b.
        for b, slab in enumerate(f):
            for c in range(b, j+1):
                line = accumulate(slab[c][c:])
                if b < c:
                    line = map(add, line, slab[c-1][c:])
                slab[c][c:] = line
        for b in range(1, j+1):
            for c in range(b, j+1):
                row = f[b][c]
                row[c:] = map(add, row[c:], f[b-1][c][c:])
        yield f[j][j][j]-1


def count(n, m, shared=True):
    return list(totals(n, m, shared))[-1]


def bits(patterns):
    return (patterns-1).bit_length()


if __name__ == "__main__":
    for m in (3, 4):
        for shared in (True, False):
            for j, value in enumerate(totals(137, m, shared), 1):
                if shared and m == 3:
                    assert value == (comb(2*j+2, j+1)//(j+2))**3-1
                if j in (1, 2, 3, 4, 8, 16, 32, 64, 137):
                    print(j, "links", m, "names shared", shared, "bits", bits(value), "patterns", value,
                          flush=True)
