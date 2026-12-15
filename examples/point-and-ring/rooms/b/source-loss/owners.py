"""One contributor may withdraw every route they support. See README.md.
The roster is numbered 1..m. In each interval 0 means absent, -1 means
at least two contributors, and a positive value names the only one.
"""
from math import comb

MANY = -1


def join(x, y):
    if x == 0 or x == y:
        return y
    if y == 0:
        return x
    return MANY


def summarize(n, m, records):
    """Input triples (left, right, contributor) use one-based closed endpoints."""
    cells = [[0] * j for j in range(1, n+1)]
    for l, r, who in records:
        if not (1 <= l <= r <= n and 1 <= who <= m):
            raise ValueError((l, r, who))
        cells[r-1][l-1] = join(cells[r-1][l-1], who)
    for j, row in enumerate(cells):
        for i in range(j-1, -1, -1):
            row[i] = join(row[i], join(row[i+1], cells[j-1][i]))
    return tuple(map(tuple, cells))


def merge(left, right):
    return tuple(tuple(join(x, y) for x, y in zip(a, b, strict=True))
                 for a, b in zip(left, right, strict=True))


def survives(cells, live, lost=0):
    """The bit for link 1 is the low bit. Use lost=0 for no withdrawal."""
    start = 0
    for end, row in enumerate(cells):
        if live >> end & 1:
            if row[start] not in (0, lost):
                return True
        else:
            start = end+1
    return False


def suffixes(n, m, shared):
    """Counts after each row, yielded from size n down to 0, m >= 2.
    table[b][a] counts completions with b many and a nonempty cells.
    """
    if n < 1 or m < 2:
        raise ValueError("positive length and at least two contributors required")
    table = [[0]*b + [1]*(n+1-b) for b in range(n+1)]
    yield table
    for j in range(n, 0, -1):
        # All successor pairs B >= b, A >= a via rectangular suffix sums.
        sums = [[0]*(j+2) for _ in range(j+2)]
        new_colors = [0]*(j+2)
        forbidden = [0]*(j+2)
        for b in range(j, -1, -1):
            running = 0
            for a in range(j, -1, -1):
                running += table[b][a]
                sums[b][a] = sums[b+1][a] + running
            new_colors[b] = new_colors[b+1] + running - table[b][b]
            forbidden[b] = forbidden[b+1] + table[b][b]
        table = [[0]*j for _ in range(j)]
        for b in range(j):
            for a in range(b, j):
                # B >= a and A > B starts an independent choice of color.
                value = sums[b][a] + (m-1)*new_colors[a]
                if not shared:
                    value -= forbidden[a+1]
                table[b][a] = value
        yield table


def count(n, m, shared=True):
    """Number of different verdict tables when at least one route was supplied."""
    if m == 1 and n >= 1:
        return comb(2*n+2, n+1)//(n+2)-1
    for table in suffixes(n, m, shared):
        pass
    return table[0][0]-1


class Book:
    """Enumerative codec for nonempty logs. Its rows are indexed from 1."""
    def __init__(self, n, m, shared=True):
        self.n, self.m, self.shared = n, m, shared
        self.counts = list(reversed(list(suffixes(n, m, shared))))
        self.size = self.counts[0][0][0]-1

    def choices(self, j, previous):
        b, a, color = previous
        for B in range(b, j+1):
            for A in range(max(a, B), j+1):
                if A == B:
                    if self.shared or B <= a:
                        yield B, A, 0
                elif B < a:
                    yield B, A, color
                else:
                    for c in range(1, self.m+1):
                        yield B, A, c

    @staticmethod
    def row(j, state):
        b, a, c = state
        return (MANY,)*b + (c,)*(a-b) + (0,)*(j-a)

    def encode(self, cells):
        if len(cells) != self.n:
            raise ValueError("wrong chain length")
        previous = (0, 0, 0)
        rank = 0
        for j, row in enumerate(cells, 1):
            for state in self.choices(j, previous):
                if self.row(j, state) == row:
                    previous = state
                    break
                rank += self.counts[j][state[0]][state[1]]
            else:
                raise ValueError("unreachable table")
        if rank == 0:
            raise ValueError("empty log")
        return rank-1

    def decode(self, label):
        if not 0 <= label < self.size:
            raise ValueError("label outside book")
        rank = label+1
        previous = (0, 0, 0)
        cells = []
        for j in range(1, self.n+1):
            for state in self.choices(j, previous):
                size = self.counts[j][state[0]][state[1]]
                if rank < size:
                    cells.append(self.row(j, state))
                    previous = state
                    break
                rank -= size
            else:
                raise ArithmeticError("bad suffix count")
        assert rank == 0
        return tuple(cells)
