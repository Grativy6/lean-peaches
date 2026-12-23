#!/usr/bin/env python3
"""A fixed, case-sensitive whole-token shelf. Python 3.8+, standard library.

Page chunks concatenate exactly. Only ASCII letters, digits and underscore
count as word characters. Offsets inside the checker start at zero.
"""
from itertools import combinations, product
import random
import re
from string import ascii_letters, digits

TOKEN = "gremlin"
WORD = frozenset(ascii_letters + digits + "_")
PATTERN = re.compile(r"(?<![A-Za-z0-9_])gremlin(?![A-Za-z0-9_])")


def contains(chunks):
    return bool(PATTERN.search("".join(chunks)))


def possible(n, observed):
    """Could the text contain a token? Fill the rest with separators."""
    for start in range(n - len(TOKEN) + 1):
        end = start + len(TOKEN)
        if observed.get(start - 1) in WORD or observed.get(end) in WORD:
            continue
        if all(observed.get(start+i, c) == c for i, c in enumerate(TOKEN)):
            return True
    return False


def examples():
    cases = [
        (["gremlin"], True), (["grem", "lin"], True),
        (["grem", "", "lin."], True), (["grem ", "lin"], False),
        (["the ", "gremlin", "!"], True), (["gremlins"], False),
        (["un", "gremlin"], False), (["gremlin", "s"], False),
        (["_gremlin"], False), (["gremlin0"], False), (["Gremlin"], False),
        (["é", "gremlin", "９"], True), (["gremlin", "Gremlin"], False),
        (["gremlin", "-", "gremlin_"], True), ([], False)
    ]
    for pieces, yes in cases:
        s = "".join(pieces)
        assert contains(pieces) == yes
        assert possible(len(s), dict(enumerate(s))) == yes
    for a, b in product([""] + [chr(i) for i in range(128)] + ["é", "９"], repeat=2):
        s = a + TOKEN + b
        expected = a not in WORD and b not in WORD
        assert contains([a, TOKEN, b]) == expected
        assert possible(len(s), dict(enumerate(s))) == expected
    print("Token and page joins checked, including every pair of ASCII boundaries.")


def mixed():
    rng = random.Random(45)
    alphabet = TOKEN + "xM_2: é"
    for _ in range(1500):
        n = rng.randrange(7, 31)
        s = [rng.choice(alphabet) for _ in range(n)]
        j = rng.randrange(n - 6)
        s[j:j+7] = TOKEN
        unknown = rng.sample(range(n), rng.randrange(4))
        seen = {i: c for i, c in enumerate(s) if i not in unknown}
        def match(fill):
            for pos, c in zip(unknown, fill):
                s[pos] = c
            return contains(s)
        # A missing letter of the token or a delimiter always suffices as a choice.
        actual = any(match(fill) for fill in product(TOKEN + " ", repeat=len(unknown)))
        assert possible(n, seen) == actual
    print("1,500 mixed partial texts checked against direct regex completions.")


def construction(n):
    count = (max(n - 6, 0) + 8) // 9
    return {min(n, 8 + 9*k) - 1: "x" for k in range(count)}


def exhaustive_minimum(n):
    # Each start has a concrete positive book surrounded by spaces.
    # A certificate must touch its token or a neighboring character,
    # otherwise we can write the token with boundaries into the unread gap.
    starts = range(max(n - 6, 0))
    masks = [sum(1 << j for j in starts if j-1 <= i <= j+7) for i in range(n)]
    def covers(indices):
        mask = 0
        for i in indices:
            mask |= masks[i]
        return mask == (1 << len(starts)) - 1
    for k in range(n + 1):
        for indices in combinations(range(n), k):
            if covers(indices):
                assert not possible(n, dict.fromkeys(indices, "x"))
                return k
    raise AssertionError(n)


def check_lengths():
    for n in range(43):
        assert exhaustive_minimum(n) == len(construction(n)), n
    for n in (*range(100), 137, 1000, 8192):
        assert not possible(n, construction(n))
    assert construction(15) == {7: "x"}
    assert construction(16) == {7: "x", 15: "x"}
    assert possible(16, {7: "x"})
    assert contains(["       x ", TOKEN])
    print("Minimum NO certificate checked by subset search for lengths 0 to 42.")
    print("Sharp examples with x, one-based positions. Length 15 uses 8. Length 16 uses 8 and 16.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions by running without -O.")
    examples()
    mixed()
    check_lengths()
