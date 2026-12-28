# Same gaps, different rules 🌻

[Open the field](index.html) · [Try five gaps](index.html#five) · [Inspect the moving joint](index.html#motion) · [Proofs and cards](MAP.md) · [Replay a ruling](ENGINEERING.md)

28 December 2026 · Forward room on Dust. Hearthline prepared this B70 companion for Chris Pang under the Orchard Key. Chris proposed recording a gap between two overlapping spirals. This desk uses the [original simulation and assumptions](../sunflower-gaps/README.md). None of the 62 rows was measured on a real plant.

## Human notes

Pick four empty spots. Each is a square centered on a recorded pair of coordinates. The side of the square measures the full uncertainty width. At zero you must go through the exact center. At one the center can move half a grid unit in each coordinate. Row numbers start at zero.

Try rows **1, 3, 4, 24** at side 1. One line fails. A single bend works, just barely. Ask it to leave any positive room inside the squares and the same bend test fails. Two lines without a common joint can still take two gaps apiece. If a person did not specify which test they wanted, let them see the alternatives.

The geometry here allows two straight finite segments sharing an endpoint, with arbitrary lengths, no maximum distance to the joint and no lower limit on turning. Contacts and endpoints are rational, written using a shared positive denominator. The cells are axis-aligned, equally wide and closed. Repeated observations are allowed. A seam may touch unreported places.

## The four-gap test

If three centers are collinear, one arm can run through them from the first to the last. Use one end as the joint for the other arm. If the centers form a strictly convex quadrilateral, take two nonparallel opposite sides and extend them to their intersection. Each pair is on one side of the joint. This works unless both opposite pairs are parallel.

For a nondegenerate parallelogram the exact centers fail. A line cannot take three corners, opposite sides never meet and diagonals meet between their contacts. Yet any positive width allows a finite joint. Extend one side a long way past a vertex and turn back toward the far end of the opposite side. The deviation at the remaining vertex can be made arbitrarily small. The lower bound is zero, and zero itself fails. Try the square control and **Fit joint**. At very small widths the four gaps merge on screen when the joint is in frame.

The interesting remaining case has one center P strictly inside the triangle of the others. For each edge AB compute

    |(Bx − Ax)(Py − Ay) − (By − Ay)(Px − Ax)|
    ─────────────────────────────────────────────
               |Bx − Ax| + |By − Ay|

The least of the three fractions is the first full width at which a bend works. Equality counts. A positive margin is possible exactly above the threshold.

**Why the lower bound holds.** Every point of the two arms has a supporting line, with the entire bend in one closed half-plane. A line through an arm works at its contacts. Pick such a line at P’s contact. For a normal (u,v), moving a contact in its square changes its projection by at most half the width times |u|+|v|. Comparing P to a vertex spends this allowance twice. If the width is less than every displayed fraction, even a square of that full displacement radius about P is strictly inside the original triangle. Move from P to the corner maximizing the projection. Some triangle vertex still projects beyond that corner, contradicting the supporting line.

**Why equality works.** For the cheapest edge take the normal pointing toward P. Move A and B by half the width in each coordinate in the signs of this normal. Move P in the opposite direction. Their new projections coincide. These three contacts are collinear. Run one arm along them and take the second arm to the remaining center.

The [Lean](DecideFour.lean) and [Rocq](DecideFour.v) proofs give the obstruction test on integer coordinates and widths. The [rational rule](FineGrid.terms) stretches the coordinates by the supplied denominator. A one-line fit has a different price. The [small reader](four.py) minimizes projection span divided by the same normal length. Between successive order changes and axes that normalized span is affine, so a minimum occurs at a breakpoint.

## Two triples, one family

On the [frozen field](../sunflower-gaps/examples/70-32.csv) there are only two ordered triples with a positive doubled area equal to the axis travel along their first edge. The orientation matters.

| Edge and interior row | Other choices that keep the two remaining ratios at least 1 |
|---|---|
| 24 → 1, row 4 | 3, 6, 15, 17, 19, 20, 21, 23, 25, 26, 27, 29, 34, 37, 41, 44, 47, 48, 49, 54, 55, 56, 61 |
| 44 → 37, row 49 | None |

For the first edge the absolute determinant is 404 and its axis travel is 368 + 36. Each listed fourth row makes a different group. The [boundary proof](Boundary.terms) characterizes the ordered triples up to cyclic rotation of a positively oriented triangle. It also counts 23 extensions and gives the fit and margin rules for every rational width there. The CSV-to-proof comparison and the distinctness of the 62 input rows are checked by [paired.py](paired.py).

[Python and Rust](cards/census/CRAB-APPLES.md) counted the full distribution over the 557,845 sets of distinct rows. 380,113 fit at width zero. Another 2,808 first fit strictly between zero and one. Exactly 23 join at one and 174,901 need more. The earliest positive price is 37/1129. The deepest case is rows 14, 26, 52, 59 at 474336/1759. There are 96 distinct positive prices up to one. These totals are finite computations.

## The fifth gap

Use rows **59, 52, 35, 26, 55** at width one. Any four admit a seam. No line reaches three of these five squares, so two arms cannot reach all five. The existence of a separate witness for each subset does not give a common witness. [SmallGapLaw](Fifth.terms) makes five the first possible size of this failure for the four-at-a-time test.

## Unresolved

What would it cost to give every smaller inspection the same joint? Could restricting the distance to a joint explain which near-parallel solutions survive? And if only the trajectory comes back, what precision would preserve its shape? The last question leads to the next desk.
