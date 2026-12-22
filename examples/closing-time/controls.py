"""Finite checks for Closing Time. Run with python3 controls.py."""

from itertools import combinations, permutations


def possible_books(n):
    """Every ordered book on n distinct IDs, shortest first."""
    ids = "ABC"[:n]
    return ["".join(p) for size in range(n + 1) for p in permutations(ids, size)]


def observations(books, d):
    for book in books:
        for lost in range(min(d, len(book)) + 1):
            for kept in combinations(book, len(book) - lost):
                yield book, "".join(kept), lost


def colorings(books, cases, k):
    # For each short observation, the survivor book could itself be intact.
    # Its mark must differ from the original's. No two short cases need differ.
    earlier = {book: [] for book in books}
    for book, kept, lost in cases:
        if lost:
            earlier[book].append(kept)

    marks = {}

    def extend(i):
        if i == len(books):
            yield tuple(marks.values())
            return
        book = books[i]
        forbidden = {marks[kept] for kept in earlier[book]}
        for color in range(k):
            if color not in forbidden:
                marks[book] = color
                yield from extend(i + 1)
                del marks[book]

    yield from extend(0)


def check_minimum(books, cases, k):
    # Search assigns colors to individual books, with no symmetry assumptions.
    assert not any(colorings(books, cases, k - 1))
    found = set(colorings(books, cases, k))
    expected = {tuple(labels[len(book) % k] for book in books)
                for labels in permutations(range(k))}
    assert found == expected
    return len(found)


def check_decoder(cases, m, max_loss):
    missed = False
    for book, kept, lost in cases:
        saved = len(book) % m
        decoded = (saved - len(kept)) % m
        assert (decoded == lost) == (lost < m)
        if lost and decoded == 0:
            missed = True
    # Losing exactly m receipts is indistinguishable from losing none.
    assert missed == (max_loss >= m)


def check_four_marks():
    def mark(book):
        if book in ("B", "AC", "CA"):
            return 3
        return len(book) % 3

    possible = {}
    for book, kept, lost in observations(possible_books(3), 2):
        possible.setdefault((mark(book), kept), set()).add(lost)
    assert all(0 not in counts or counts == {0} for counts in possible.values())
    assert possible[3, ""] == {1, 2}
    print("Four marks, d=2: B and AC both leave mark 3 and no receipts. Loss is 1 or 2.")


def check_family():
    """Use the fresh blocks from the Lean proof, for empty and nonempty books."""
    from itertools import chain
    checked = 0
    for survivors in ((), (8,), (10, 5, 70), (0, 1, 2, 3)):
        for d in range(2, 11):
            def variant(k):
                start = sum(survivors) + 1 + (d + 1) * k
                return survivors + tuple(range(start, start + k))

            family = {variant(k) for k in range(1, d + 1)}
            for original in family:
                assert len(set(original)) == len(original)
                assert not any(set(book) < set(original) for book in family)
            assert survivors not in family
            assert {len(book) - len(survivors) for book in family} == set(range(1, d + 1))
            extras = list(chain.from_iterable(book[len(survivors):] for book in family))
            assert len(extras) == len(set(extras))
            checked += 1
    print(f"Checked {checked} families with every positive loss count under one stamp.")


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so that checks are enabled.")
    print("IDs  d  books  minimum  labeled optima")
    for n in range(4):
        books = possible_books(n)
        for d in range(n + 2):  # Include a bound larger than the whole universe.
            cases = list(observations(books, d))
            k = min(d + 1, n + 1)
            total = check_minimum(books, cases, k)
            print(f"{n:3} {d:2} {len(books):6} {k:8} {total:15}")
            for m in range(1, n + 3):
                check_decoder(cases, m, min(n, d))
    print("All optima are relabelings of length modulo the minimum.")
    print("In these tests the cyclic decoder recovers every loss count exactly when min(n, d) < m.")
    check_four_marks()
    check_family()


if __name__ == "__main__":
    main()
