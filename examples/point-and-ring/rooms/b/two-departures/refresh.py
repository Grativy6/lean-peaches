"""One more possible withdrawal on a fixed line of links.
Number contributors and links from zero. W is a bit mask. A cell is
a mask of the exact remaining contributors, or MANY if above its limit.
The sender knows the actual support. The receiver knows its old table.
"""
from itertools import combinations
from math import comb

MANY = -1


def raw(n, m, records):
    """Independent copies of turns are allowed. Return the uncapped table."""
    rows = [[0]*(j+1) for j in range(n)]
    for left, right, who in records:
        if not 0 <= left <= right < n or not 0 <= who < m:
            raise ValueError("invalid record")
        rows[right][left] |= 1 << who
    for j in range(n):
        for i in range(j-1, -1, -1):
            rows[j][i] |= rows[j-1][i] | rows[j][i+1]
    return tuple(map(tuple, rows))


def truncate(cell, k):
    return MANY if cell == MANY or cell.bit_count() > k else cell


def project(table, k, lost=0):
    """Input must be raw or recorded at allowance >= k + number lost."""
    return tuple(tuple(MANY if x == MANY else truncate(x & ~lost, k)
                       for x in row) for row in table)


def answer(table, up, lost=0):
    """Requires at most the recorded allowance in distinct names lost."""
    start = 0
    for j, row in enumerate(table):
        if up >> j & 1:
            if row[start] & ~lost:
                return True
        else:
            start = j+1
    return False


def ways(z, colors):
    """For each row, counts by previous overflow width. See upgrade.md."""
    end = [1]*(len(z)+1)
    result = [end]
    for j in reversed(range(len(z))):
        old, current = z[j-1] if j else 0, z[j]
        if not 0 <= old <= current <= j+1:
            raise ValueError("invalid row shape")
        line = [0]*(current+1)
        run = 0
        for t in range(current, -1, -1):
            run += end[t]*(colors if old <= t < current else 1)
            line[t] = run
        result.append(line)
        end = line
    return list(reversed(result))


def full(n, colors):
    return ways(list(range(1, n+1)), colors)[0][0]


def largest(n, m, k, h):
    """Worst number of possible replies. k = old budget, h already gone."""
    if not (0 <= h <= k+1 and 0 <= k and m > k+1):
        raise ValueError("requires a possible survivor")
    return full(n, comb(m-h, k+1-h))


class Upgrade:
    """Codebook for a shared previous summary, roster, allowance and named set.
    lost=0 upgrades in advance. lost nonzero gives the new table after the
    known withdrawal. Some unused labels can occur for restricted old tables.
    """
    def __init__(self, before, m, k, lost=0):
        h = lost.bit_count()
        if not (0 <= lost < 1 << m and 0 <= k and h <= k+1 < m):
            raise ValueError("invalid known departure or budget")
        self.amount = k+1-h
        self.k, self.lost, self.old = k, lost, before
        pool = [a for a in range(m) if not lost >> a & 1]
        self.colors = [sum(1 << a for a in group)
                       for group in combinations(pool, self.amount)]
        self.z = [row.count(MANY) for row in before]
        self.ways = ways(self.z, len(self.colors))
        self.size = self.ways[0][0]
        self.bits = (self.size-1).bit_length()

    def encode(self, actual):
        """Encode after checking the old answers. actual contains exact masks."""
        if project(actual, self.k) != self.old:
            raise ValueError("wrong starting report")
        wanted = project(actual, self.amount, self.lost)
        rank, lower = 0, 0
        for j, z in enumerate(self.z):
            # Old exact entries can overflow the new, smaller allowance too.
            # They are reconstructed from the old table without a label.
            t = wanted[j][:z].count(MANY)
            rank += self.ways[j][lower]-self.ways[j][t]
            if (self.z[j-1] if j else 0) <= t < z:
                rank += self.colors.index(wanted[j][t])*self.ways[j+1][t]
            lower = t
        return rank

    def decode(self, label):
        """Read a label from a matching encoder. No authenticity check."""
        if not 0 <= label < self.size:
            raise ValueError("label outside book")
        result = []
        lower = 0
        for j, z in enumerate(self.z):
            old = self.z[j-1] if j else 0
            t = lower
            while t < z and label >= self.ways[j][t]-self.ways[j][t+1]:
                label -= self.ways[j][t]-self.ways[j][t+1]
                t += 1
            row = [MANY]*t
            if t < z:
                if t < old:
                    color = result[j-1][t]
                else:
                    index, label = divmod(label, self.ways[j+1][t])
                    color = self.colors[index]
                row.extend([color]*(z-t))
            row.extend(truncate(x & ~self.lost, self.amount) for x in self.old[j][z:])
            result.append(tuple(row))
            lower = t
        assert label == 0
        return tuple(result)
