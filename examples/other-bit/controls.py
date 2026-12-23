"""Symmetric pulse shapes on a continuous wall. Python 3.9+, standard library.

Christopher D. Pang with Hearthline.

For each speed compute the pointwise peak as a function of the share a
in each outside quarter. Use direct convolution from a cold start, then
take the upper envelope of all candidate readings. No profile grid.
"""
from collections import defaultdict
from decimal import Decimal, localcontext
from fractions import Fraction


TICKS = 80                 # one interval
SLICE = 7                  # 4 * 7 / 80 = 0.35
PULSES = 12
SCALE = 10**45
HALF = Fraction(1, 2)


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


def kernel():
    """Heat per unit share from one illuminated tick, by age in ticks.

    The exact integral over one tick gives (1-q)/(10*SLICE*r), where
    r is the cooling exponent per tick and q = exp(-r). Round each weight
    once. All subsequent sums and intersections use integers or fractions.
    This is a high-precision numerical control, not an exact real proof.
    """
    with localcontext() as context:
        context.prec = 60
        r = Decimal(2).ln() / (3 * TICKS)
        q = (-r).exp()
        first = SCALE * (1 - q) / (10 * SLICE * r)
        length = (PULSES - 1) * TICKS + 4 * SLICE
        return [round(first * q**age) for age in range(length)]


def candidates(speed, weights):
    """Return (slope, intercept) -> list of (angle, time) witnesses.

    Between angular breakpoints, all events keep their order. Their times
    are fixed or move with slope 1/speed. At each event the heat therefore
    has the form constant + coefficient * exp(+/- lambda*x/speed), so an
    endpoint suffices. At a fixed angle each constant-rate segment is
    monotone. Dark segments cannot raise a peak.
    """
    # Measure angles in units of one tick of rotation. All breakpoints
    # and all edge times there are integers for these two speeds.
    turn = 360 * TICKS // speed
    radius = 150 * TICKS // speed
    angles = sorted({(j * TICKS + k * SLICE + side) % turn
                     for j in range(PULSES) for k in range(5)
                     for side in (-radius, radius)})
    lines = defaultdict(list)
    for x in angles:
        def lit(t):
            # Test the midpoint of [t,t+1]. No edge is inside this tick.
            return (2*x - 2*t - 1 + 2*radius) % (2*turn) < 4*radius

        inner, outer = [], []
        for j in range(PULSES):
            for k in range(4 * SLICE):
                t = j * TICKS + k
                if not lit(t):
                    continue
                group = inner if SLICE <= k < 3 * SLICE else outer
                group.append(t)
                if (k+1) % SLICE and lit(t+1):
                    continue
                # Evaluate at the slice end or when the point leaves the light.
                middle = sum(weights[t-u] for u in inner)
                ends = sum(weights[t-u] for u in outer)
                # 2*SCALE*H(a) = middle + 2*a*(ends - middle).
                line = (2 * (ends - middle), middle)
                lines[line].append((x * speed / TICKS, (t+1) / TICKS))
        # Each group gets two quarters in ten pulses' worth of light.
        require(len(inner) == len(outer) == 20 * SLICE, "dose mismatch")
    print(f"{speed} deg: {len(angles)} angles, {sum(map(len, lines.values()))} "
          f"lit segment ends, {len(lines)} distinct lines")
    return lines


def value(line, a):
    m, b = line
    return m * a.numerator + b * a.denominator


def peak(lines, a):
    return Fraction(max(value(line, a) for line in lines),
                    2 * SCALE * a.denominator)


def envelope(lines):
    """Follow each leader to the first crossing with a steeper line."""
    left = Fraction(0)
    while left < HALF:
        leader = max(lines, key=lambda line: (value(line, left), line[0]))
        m, b = leader
        right = min([HALF] + [Fraction(b-c, n-m) for n, c in lines if n > m])
        require(left < right, "envelope failed to advance")
        # Dominance at both ends gives dominance throughout this interval.
        require(value(leader, right) == max(value(line, right) for line in lines),
                "missed a leader")
        yield left, right, leader
        left = right


def locations(lines, a):
    top = max(value(line, a) for line in lines)
    hits = sorted((t, x) for line in lines if value(line, a) == top
                  for x, t in lines[line])
    return " ".join(f"({x:g}, {t:g})" for t, x in hits)


def crossings(first, second, cuts):
    """The difference of the envelopes is affine on each common piece."""
    gaps = {a: peak(second, a) - peak(first, a) for a in cuts}
    roots = {a for a in cuts if gaps[a] == 0}
    for left, right in zip(cuts, cuts[1:]):
        lo, hi = gaps[left], gaps[right]
        require(lo or hi, "whole interval tied")
        if lo * hi < 0:
            roots.add(left + (right-left) * lo / (lo-hi))
    return sorted(roots)


def main():
    weights = kernel()
    runs = []
    cuts = {Fraction(0), HALF}
    print("H = intercept + slope*a. Witnesses are (degrees, time).")
    for speed in (60, 150):
        lines = candidates(speed, weights)
        runs.append(lines)
        pieces = list(envelope(lines))
        print(f"  a=0: {locations(lines, Fraction(0))}")
        for left, right, (m, b) in pieces:
            cuts.add(right)
            print(f"  {float(left):.12f} < a < {float(right):.12f}  "
                  f"H = {b/(2*SCALE):.15f} {m/(2*SCALE):+.15f}*a")
            print("    inside:", locations(lines, (left+right)/2))
            print("    at right endpoint:", locations(lines, right))

    first, second = runs
    roots = crossings(first, second, sorted(cuts))
    require(len(roots) == 1, f"found {len(roots)} ties")
    tie = roots[0]
    require(peak(first, tie) == peak(second, tie), "tie mismatch")
    print(f"Speed tie a = {float(tie):.15f}, peak = {float(peak(first, tie)):.15f}")
    print(" a      peak 60         peak 150        gap (150-60)    lower")
    # Published 20/25/30% controls plus the two profiles bracketing the tie
    # and the two limiting profiles, rounded to nine places.
    expected = {
        0: (.406784615, .413153025), 20: (.398708483, .398981289),
        25: (.398724777, .398781234), 26: (.398728036, .398741223),
        27: (.398731295, .398701212), 30: (.398741071, .398581179),
        50: (.398806246, .397780961),
    }
    for pct, reference in expected.items():
        a = Fraction(pct, 100)
        p, q = (float(peak(lines, a)) for lines in runs)
        require((round(p, 9), round(q, 9)) == reference, f"peak mismatch at {pct}%")
        require((p < q and a < tie) or (q < p and a > tie), "winner mismatch")
        print(f"{pct:2}%  {p:.12f}  {q:.12f}  {q-p:+.12f}  {60 if p < q else 150:4}")
    print("Lower peak: 60 deg for 0 <= a < tie, 150 deg for tie < a <= 0.5.")


if __name__ == "__main__":
    main()
