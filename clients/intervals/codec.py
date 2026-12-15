"""Exact integer labels for a nonempty log of intervals on links 1..n.

The receiver may lose any links and ignore at most one named interval.
A label answers that family of queries. It does not reproduce the log.
"""
from math import comb

Interval = tuple[int, int]


def check_interval(n, pair):
    if not isinstance(pair, (list, tuple)) or len(pair) != 2:
        raise ValueError("Expected two endpoints")
    a, b = pair
    if type(a) is not int or type(b) is not int or not 1 <= a <= b <= n:
        raise ValueError("Use whole endpoints with 1 <= left <= right <= n")
    return a, b


def validate(n, turns):
    if type(n) is not int or n < 1:
        raise ValueError("The line needs a positive number of links")
    rows = [check_interval(n, t) for t in turns]
    if not rows or len(rows) != len(set(rows)):
        raise ValueError("Supply a nonempty list of distinct intervals")
    return rows


def layers(n, turns):
    """Count contained records by inclusion-exclusion, including each record itself."""
    present = set(validate(n, turns))
    counts = [[0]*(n+1) for _ in range(n+2)]
    minimal, backups = [], []
    for a in range(n, 0, -1):
        for b in range(a, n+1):
            inside = counts[a+1][b] + counts[a][b-1] - counts[a+1][b-1]
            seen = (a, b) in present
            counts[a][b] = inside + seen
            if seen and inside == 0:
                minimal.append((a, b))
            if seen and inside == 1:
                backups.append((a, b))
    return minimal[::-1], backups[::-1]


def witness(n, turns, lost=(), withdrawn=None):
    """Return a surviving route, or None. This accepts either a raw log or a decoded list."""
    rows = validate(n, turns)
    lost = list(lost)
    if not all(type(i) is int and 1 <= i <= n for i in lost):
        raise ValueError("Unknown link")
    if withdrawn is not None:
        withdrawn = check_interval(n, withdrawn)
    for a, b in sorted(rows, key=lambda i: (i[1]-i[0], i[0])):
        if (a,b) != withdrawn and all(not a <= i <= b for i in lost):
            return a, b
    return None


def _rank_set(values):
    """Colexicographic rank of a sorted combination of zero-based positions."""
    return sum(comb(value, i) for i, value in enumerate(values, 1))


def _unrank_set(width, size, rank):
    result = []
    for i in range(size, 0, -1):
        width -= 1
        while comb(width, i) > rank:
            width -= 1
        rank -= comb(width, i)
        result.append(width)
    return result[::-1]


def _rank_cell(prev, a, b, after, group):
    # Eligible containing intervals use rows prev+1..a and columns b..after-1.
    w, h = a-prev, after-b
    size = len(group)
    rank = sum(comb(w, j)*comb(h, j) for j in range(size))
    rank += _rank_set([x-prev-1 for x, _ in group])*comb(h, size)
    rank += _rank_set([y-b for _, y in group])
    # The singleton consisting of the minimal interval itself is excluded.
    omitted = 1 + (w-1)*h
    return rank - int(rank > omitted)


def _unrank_cell(prev, a, b, after, label):
    w, h = a-prev, after-b
    omitted = 1 + (w-1)*h
    label += int(label >= omitted)
    for size in range(min(w,h)+1):
        ways = comb(w, size)*comb(h, size)
        if label < ways:
            left, right = divmod(label, comb(h, size))
            starts = _unrank_set(w, size, left)
            ends = _unrank_set(h, size, right)
            return [(prev+1+x, b+y) for x,y in zip(starts, ends)]
        label -= ways
    raise ValueError("Invalid cell")


class Codebook:
    """Build once for an agreed length, then use for any log of that length."""

    def __init__(self, n):
        if type(n) is not int or n < 1:
            raise ValueError("Use a positive whole number of links")
        self.n = n
        # At (i,j), i is the previous left endpoint and j the next right endpoint.
        self.factor = [[0]*(n+1) for _ in range(n+1)]
        for w in range(1,n+1):
            for h in range(1,n+1):
                self.factor[w][h] = self.factor[w-1][h] + self.factor[w][h-1] + 1

        # Expand the same Pascal identity inside the sum over possible
        # next endpoints. Reuse the cell below and the cell to the right.
        # The latter includes one extra possible start at j+1. Removing
        # that row leaves a cubic computation and the same label order.
        self.tails = [[0]*(n+1)+[1] for _ in range(n+1)]
        suffix = [0]*(n+1)
        for j in range(n,0,-1):
            rectangle = 0
            for i in range(j-1,-1,-1):
                suffix[i+1] += self.tails[i+1][j+1]
                rectangle += suffix[i+1]
                value = self.tails[i+1][j] + rectangle
                if j < n:
                    cell = self.factor[j+1-i]
                    overhang = self.tails[j+1]
                    value += self.tails[i][j+1]
                    for y in range(j+2,n+2):
                        value -= cell[y-j-1]*overhang[y]
                self.tails[i][j] = value
        self.count = sum(self.tails[0][1:n+1])
        self.bits = (self.count-1).bit_length()
        self.width = (self.bits+7)//8

    def _choices(self, i, j):
        for a in range(i+1, j+1):
            for after in range(j+1, self.n+2):
                yield a, after, self.factor[a-i][after-j]*self.tails[a][after]

    def rank(self, turns):
        minima, backups = layers(self.n, turns)
        j = minima[0][1]
        rank = sum(self.tails[0][1:j])
        prev = 0
        for k, (a,b) in enumerate(minima):
            after = minima[k+1][1] if k+1 < len(minima) else self.n+1
            for x, y, block in self._choices(prev,b):
                if x == a and y == after:
                    break
                rank += block
            group = [(l,r) for l,r in backups if prev < l <= a and b <= r < after]
            rank += _rank_cell(prev, a, b, after, group)*self.tails[a][after]
            prev = a
        return rank

    def unrank(self, rank):
        if type(rank) is not int or not 0 <= rank < self.count:
            raise ValueError("Unknown label for this line length")
        j = 1
        while rank >= self.tails[0][j]:
            rank -= self.tails[0][j]
            j += 1
        prev = 0
        result = []
        while j <= self.n:
            for a, after, block in self._choices(prev, j):
                if rank < block:
                    break
                rank -= block
            digit, rank = divmod(rank, self.tails[a][after])
            result.append((a,j))
            result.extend(_unrank_cell(prev, a, j, after, digit))
            prev, j = a, after
        return sorted(result)

    def pack(self, turns) -> bytes:
        return self.rank(turns).to_bytes(self.width, "big")

    def unpack(self, data: bytes) -> list[Interval]:
        if not isinstance(data, bytes) or len(data) != self.width:
            raise ValueError("Unexpected label length")
        return self.unrank(int.from_bytes(data, "big"))
