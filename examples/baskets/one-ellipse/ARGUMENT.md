# What twenty extra points fail to tell us

[Two clocks](index.html) · [Result](README.md) · [Proof map](MAP.md)

## The observation rule

Use the coordinates from the simulated sunflower with one unit equal to 0.001 of a disk radius. At tick i out of 48 take the optimal bend point at fraction i/48 of maximum clearance.

~~~text
w = 1 − 497i / 67008
X = 641 − w       Y = 148 + w       Z = 396 − w       H = 438 + w
L = 308X − 379Y   J = 874H + 1078Z  N = XH + YZ
(x,y) = ((ZL + XJ)/(2N), (HL − YJ)/(2N)).
~~~

The short clock takes every fourth tick, the long clock every third. Both include the ends. Their overlap consists of the five multiples of twelve, so their union has 13 + 17 − 5 = 25 ticks. Write the nearest coordinate at n places as u/10ⁿ. A possible coordinate is at most 1/(2·10ⁿ) from that report. Both endpoints count.

For every nonzero real conic, ask whether **for each tick there exists a point** on that conic in its box. Different conics can use different points. There is no assumption that a candidate curve follows the same physical timing law.

## One rival suffices

The original hyperbola has coefficients (290, −1623, −245, −198825, 274110, −131857839) in the order x², xy, y², x, y, 1. Call its polynomial H₀. To make a nearby rival, take local coordinates

~~~text
L = (1000000(y + 86.3949) − 409034(x − 844.59)) / 120
M = 2(x − 844.59)
E = 1000000 H₀ − 27L² + 12LM − 20L + 8M + e.
~~~

Choose the constant e so E vanishes at (844.590465733440, −86.394703248041). The linear coordinates follow the narrow arc, with L almost normal to the chord. The L² term can change the global conic type while barely moving this short stretch. A numerical search suggested the coefficients. The [reconstruction](data.py) starts from the displayed rational recipe, expands E exactly, clears denominators and removes the common factor. Its [integer coefficients and determinants](results/Agreement.txt) are recorded in full.

For a polynomial ax² + bxy + cy² + dx + ey + f, the discriminant b²−4ac has opposite signs in our two examples. Both homogeneous determinants are nonzero. The second curve has a real point, so the negative discriminant gives a real ellipse.

The anchor is the witness for tick 24. For every other tick draw a line through the anchor with integer direction (10¹⁶, j). Substitution gives a quadratic with one known root at the anchor. If Q is the quadratic part of E, the other point is

~~~text
A − ((∇E(A) · v) / Q(v)) v.
~~~

The [table](examples/points.json) gives all 24 slope numerators j and the exact points, written as homogeneous triples (X,Y,T) for (X/T,Y/T). The script intersects the boxes from zero through eleven places, bisects a diagonal and tests nearby integer directions. The proof needs only the resulting directions. It checks the exact polynomial equations, positive denominators and the strict inequalities

~~~text
2 |10ⁿX − uT| < T     and     2 |10ⁿY − vT| < T
~~~

against the same printed pair (u,v) as the true point, separately for each n from zero through eleven. We never infer the coarser claims by assuming rounding cells nest. At tick 32 one of the ellipse coordinates sits only about 0.425% of an eleven-place box width from the boundary.

## Why every rival fails from twelve onward

The five quarter readings occur at ticks 0, 12, 24, 36 and 48. The two proofs establish that evaluating the new integer formula at 12j multiplies both numerators and the denominator in Basket 76 by exactly 144. Canceling the common positive factor gives identical reporting conditions.

Suppose a nonzero conic meets every square. Select its five points in the shared squares. The pinned five-point argument gives a proper hyperbola through them and a nonvanishing minor. Translate the first point to the origin. Both polynomials now have zero constant. The minor makes the two five-tuples of remaining coefficients proportional. A nonzero scaling preserves the positive discriminant and nonzero determinant, so the candidate must also be a proper hyperbola.

The transfer uses a quadratic scale factor for the discriminant and a cubic one for the determinant. The proofs use cross-products and never divide by a coefficient they have not checked. Translation preserves the expression ae²−bde+cd²+(b²−4ac)f, which is minus four times the determinant. In [RealDials](rocq/RealDials.v) the real-number statement converts out of the twelve-place coordinate units. It also proves that the generating hyperbola meets every box at every precision. The universal statement cannot hold merely for lack of candidates.

## Test the link between the checks

In a separate control, change 497 to 498 in the width formula. This changes the schedule on the algebraic curve and extends the last point beyond the specified arc. All 25 new points still pass the hyperbola incidence check. All 25 ellipse points still pass their own check. Only tick zero retains a shared eleven-place report. Both provers accept the altered incidence statement and reject the corresponding shared-report statement. The Rust reader also checks the equations of the two moving arms, which pin down the intended time.
