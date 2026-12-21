"""Independent six-residue check. Optional, never used to reduce the main run."""

from itertools import product


def sq(x):
    return sum(t * t for t in x)


def invariant(x, z, modulus):
    return (
        (5 * sq(x) + sq(z)) % modulus,
        2 * sum(a * b for a, b in zip(x, z)) % modulus,
    )


def test():
    D, I, C = set(), set(), set()
    for a, b, c, d, e, f in product(range(4), repeat=6):
        x = (a, b, c)
        y = (d, e, f)
        z = tuple(2 * w - v for v, w in zip(x, y))
        ab = invariant(x, z, 16)
        if sum(x) % 2:
            if all((y[j] - x[j] + y[(j + 1) % 3]) % 2 for j in range(3)):
                D.add(ab)
            # Here y ranges independently as the free rational z' mod 4.
            C.add(invariant(x, y, 8))
        if all((y[j] - x[j] + x[(j + 1) % 3]) % 2 for j in range(3)):
            I.add(ab)
    both = D & I
    transformed = {
        (((3 * A - 5 * B) // 2) % 8, ((3 * B - A) // 2) % 8) for A, B in both
    }
    print("D and I mod 16", sorted(both), "after scaling mod 8", sorted(transformed))
    print("Allowed C mod 8", sorted(C))
    assert (
        both == {(2, 6), (10, 14)} and transformed == {(4, 0)} and not transformed & C
    )
    print("No odd measurement.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Keep assertions enabled")
    test()
