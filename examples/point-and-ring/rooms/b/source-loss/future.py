"""All possible additional logs, including pressure ownership, for n <= 2.
Independent direct bit tables for two contributors. The original log has
every pressure supported and at least one turn. The extension can be empty.
"""
from hashlib import sha256
from pathlib import Path
from owners import count, summarize, join

def verify(n):
    intervals = [(l, r, (1 << r)-(1 << (l-1)))
                 for l in range(1, n+1) for r in range(l, n+1)]
    end = n + len(intervals)
    mask = (1 << end)-1
    links = (1 << n)-1
    options = range(1 << (2*end))
    def signature(pair):
        a, b = pair & mask, pair >> end
        bits = 0
        for records in (a | b, b, a):
            for visible in range(1 << n):
                yes = any(records >> (n+i) & 1 and records & visible & req == req
                          for i, (_, _, req) in enumerate(intervals))
                bits = (bits << 1) | int(yes)
        return bits
    def labels(pair):
        a, b = pair & mask, pair >> end
        pressure = tuple(join(int(a >> i & 1), 2*int(b >> i & 1)) for i in range(n))
        turns = [(l, r, owner) for i, (l, r, _) in enumerate(intervals)
                 for owner, part in ((1, a), (2, b)) if part >> (n+i) & 1]
        return pressure, summarize(n, 2, turns)
    answer = [signature(pair) for pair in options]
    profiles, now = {}, {}
    initial = 0
    for pair in options:
        pooled = (pair & mask) | (pair >> end)
        if pooled & links != links or not pooled >> n:
            continue
        initial += 1
        simple = labels(pair)
        whole = tuple(answer[pair | addition] for addition in options)
        assert profiles.setdefault(whole, simple) == simple
        now.setdefault(answer[pair], set()).add(simple)
    assert len(profiles) == len(set(profiles.values())) == 3**n * count(n, 2)
    assert initial == 3**n * (4**len(intervals)-1)
    print(n, "links", initial, "logs", len(options), "additions",
          initial*len(options)*3*(1<<n), "decisions", len(now), "now",
          len(profiles), "with additions", "max refinements", max(map(len, now.values())))
    if n == 1:
        # A has the pressure and the turn. B may independently have the pressure.
        single, duplicate = 3, 3 | (1<<end)
        new_turn = 2<<end
        assert answer[single] == answer[duplicate]
        assert answer[single | new_turn] != answer[duplicate | new_turn]

if __name__ == "__main__":
    verify(1)
    verify(2)
    for n in (4, 137):
        k = 3**n * count(n, 2)
        print(n, "links", k, "extension profiles,", (k-1).bit_length(), "bits")
