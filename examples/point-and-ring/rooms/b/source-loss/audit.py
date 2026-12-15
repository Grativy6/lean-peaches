"""Independent direct truth tables, previous byte and codec checks."""
from collections import defaultdict
from hashlib import sha256
from itertools import product
from pathlib import Path
import json
from math import comb
import platform
import re
from owners import summarize, merge, count, Book, survives

HERE = Path(__file__).resolve().parent
PRIOR = HERE.parents[4]/"clients"/"intervals"


def bits(k):
    return (k-1).bit_length()


def complete(n, m):
    """Compute answers by scanning each sender's raw lists, without any cell rule."""
    intervals = [(i, j, (1 << j) - (1 << (i-1)))
                 for i in range(1, n+1) for j in range(i, n+1)]
    masks = range(1 << len(intervals))
    available = [sum(1 << k for k, (_, _, needed) in enumerate(intervals)
                     if live & needed == needed) for live in range(1 << n)]
    # A bit per live-link set. Union of route lists is a bitwise OR of answers.
    direct = [sum(1 << live for live, usable in enumerate(available) if log & usable)
              for log in masks]
    labels = None
    if (n, m) == (4, 2):
        html = (PRIOR/"index.html").read_text(encoding="utf8")
        book = json.loads(re.search(r"const book\s*=\s*(\[.*?\]);", html, re.S)[1])
        # Identify the existing byte by matching every possible old answer.
        def original(log):
            return (direct[log],) + tuple(direct[log & ~(1 << i)]
                                          for i in range(len(intervals)))
        inverse = {original(log): i for i, log in enumerate(book)}
        assert len(book) == len(inverse) == 156
        labels = [-1] + [inverse[original(log)] for log in masks if log]
        assert labels[3] == labels[7] == 0x37
        assert direct[4] >> 7 & 1 and not (direct[0] >> 7 & 1)
    answers = (defaultdict(set), defaultdict(set))
    sizes = [0, 0]
    # For each log sent by each person, the loss of owner i leaves all others.
    for logs in product(masks, repeat=m):
        union, exclusive = 0, True
        for log in logs:
            if union & log:
                exclusive = False
            union |= log
        if not union:
            continue
        if m == 2:
            key = (direct[union], direct[logs[1]], direct[logs[0]])
        else:
            after = []
            for gone in range(m):
                yes = 0
                for who, log in enumerate(logs):
                    if gone != who:
                        yes |= direct[log]
                after.append(yes)
            key = (direct[union], *after)
        old = labels[union] if labels else 0
        if exclusive:
            answers[0][old].add(key)
            sizes[0] += 1
        answers[1][old].add(key)
        sizes[1] += 1
    for shared in (False, True):
        groups = answers[shared]
        truth = set.union(*groups.values())
        codec = Book(n, m, shared)
        assert len(truth) == codec.size == count(n, m, shared)
        assert sizes[shared] == (2**m if shared else m+1)**len(intervals)-1
        for label in range(codec.size):
            table = codec.decode(label)
            assert codec.encode(table) == label
            replies = tuple(sum(1 << live for live in range(1 << n)
                                if survives(table, live, gone)) for gone in range(m+1))
            truth.remove(replies)
        assert not truth
        print("n", n, "roster", m, "shared", shared, "logs", sizes[shared],
              "patterns", codec.size, "bits", bits(codec.size))
        if labels:
            worst = max(groups, key=lambda i: len(groups[i]))
            pair = sum(map(len, groups.values()))
            k = len(groups[worst])
            assert worst == 0 and len(groups) == 156
            assert (len(groups[0x37]), k, pair) == (
                (9, 173, 4358) if shared else (8, 70, 2694))
            print("0x37", len(groups[0x37]), "worst byte", hex(worst), k,
                  "extra bits", bits(k), "union of question families", pair, bits(pair))


def direct_merge():
    samples = [(i, j) for i in range(1, 4) for j in range(i, 4)]
    records = [[(l, r, k+1) for j, (l, r) in enumerate(samples) if mask >> j & 1]
               for k in range(2) for mask in range(64)]
    first = records[:64]
    second = records[64:]
    a = [summarize(3, 2, x) for x in first]
    b = [summarize(3, 2, x) for x in second]
    for i, x in enumerate(first):
        for j, y in enumerate(second):
            combined = merge(a[i], b[j])
            assert combined == summarize(3, 2, x+y)
            for live in range(8):
                for lost in range(3):
                    ok = any(who != lost and all(live >> z & 1 for z in range(l-1, r))
                             for l, r, who in x+y)
                    assert survives(combined, live, lost) == ok
    print("4096 mergers and 98304 direct decisions match")
    base = [(1, 1, 1), (1, 2, 1)]
    plus = [(1, 3, 2)]
    for shared in (False, True):
        codec = Book(4, 2, shared)
        for records in (base, base+plus):
            index = codec.encode(summarize(4, 2, records))
            print("byte 0x37", "shared", shared, "long route", len(records) == 3,
                  "label", index, "after A leaves", survives(codec.decode(index), 7, 1))
    x = [(1, 1, 1), (1, 1, 2)]
    y = [(1, 1, 1), (1, 1, 3)]
    assert summarize(1, 3, x) == summarize(1, 3, y)
    assert not any(who not in (1, 2) for _, _, who in x)
    assert any(who not in (1, 2) for _, _, who in y)


def forward(n, m, shared):
    """Independent prefix count, extending histories by one last row."""
    rows = [[1]]
    for j in range(1, n+1):
        more = []
        for B in range(j+1):
            u = min(B, j-1)
            line = [0]*B
            running = 0
            for A in range(B, j+1):
                v = min(A, j-1)
                subtotal = rows[u][v]
                if A > B:
                    subtotal += (m-1)*rows[u][u]
                elif B and not shared:
                    subtotal -= rows[B-1][B-1]
                running += subtotal
                line.append(running + (more[B-1][A] if B else 0))
            more.append(line)
        rows = more
    return rows[n][n]-1


def long_chain():
    n = 137
    cat = comb(2*n+2, n+1)//(n+2)
    for m in (2, 3, 4):
        for shared in (False, True):
            result = count(n, m, shared)
            assert result == forward(n, m, shared)
            if m == 2 and shared:
                assert result == cat**2-1
            print(n, "roster", m, "shared", shared, bits(result), "bits", result)
    codec = Book(n, 2)
    log = [(j, j, 1+j%2) for j in range(1, n+1)] + [(1, 54, 1), (53, 54, 2)]
    board = summarize(n, 2, log)
    label = codec.encode(board)
    assert codec.decode(label) == board
    for i in (0, codec.size//2, codec.size-1):
        assert codec.encode(codec.decode(i)) == i
    print(n, "four round trips passed")


if __name__ == "__main__":
    print("Python", platform.python_version())
    for case in [(1, 3), (2, 4), (3, 2), (3, 3), (4, 2)]:
        complete(*case)
    direct_merge()
    long_chain()
    for path in [HERE/"owners.py", HERE/"audit.py", PRIOR/"index.html", PRIOR/"README.md"]:
        print(path.name, sha256(path.read_bytes()).hexdigest())
