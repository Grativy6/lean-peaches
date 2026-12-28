# How two pivoting lines draw a hyperbola

[Result](README.md) · [Try it](index.html) · [Replay](MAP.md)

## The exact question

We keep the [62 simulated vacancies](examples/70-32.csv) from the two overlapping sunflower grids. Coordinates are measured in thousandths of a disk radius and y increases down the screen. A contact must lie inside a closed unit square about each recorded position. Leaving a margin c from all four edges leaves a square of side w = 1 − 2c.

In [Two midpoints](lean/pinned/TwoMidpoints.lean) we found the gentlest change of heading of a two-segment path through seven distinct squares. The bend is a free common endpoint. For 899/1396 ≤ w ≤ 1, rows 11, 2, 22, 57 and 56, 54, 61 are the only winning set. Here we ask for every joint of every minimizing path, allowing the arm labels to be exchanged and the lengths to vary.

The result depends on the rule connecting both rotations. Merely specifying two fixed pivots would leave the directions free to change independently.

## Why the optimizer has only one joint

Write X = 641 − w, Y = 148 + w, Z = 396 − w and H = 438 + w. The earlier construction gives opening tangent N/K, where N = XH + YZ and K = XZ − YH. The travel turn is the supplement of the angle between the arms.

The previous direction test forces four specific contacts on the two arms of a competitive seam. The displacements from 11 to 22 and from 56 to 61 are (a,−b) and (g,h), with a ≥ X, 0 < b ≤ Y, g ≥ Z and 0 < h ≤ H. Equality in the opening bound requires

~~~text
0 = N(ag−bh) − K(ah+bg)
  = (Ya−Xb)(Zg+Hh) + (Hg−Zh)(Xa+Yb).
~~~

The two terms are nonnegative. Each second factor is positive. Hence Ya = Xb and Hg = Zh, forcing all four displacement bounds to be equalities. The contacts then occupy opposite corners, so the lines run through the midpoints A = (−189.5,154) and B = (437,−539). [OptimalJoint](lean/OptimalJoint.lean) derives the equations from the finite segments themselves.

~~~text
2(Yx + Xy) = L = 308X − 379Y
2(Hx − Zy) = R = 874H + 1078Z
~~~

Because N > 0 the lines intersect at exactly one point

~~~text
C(w) = ((ZL + XR)/(2N), (HL − YR)/(2N)).
~~~

The inherited finite construction attains this intersection at every admitted width. These two steps rule out both an extra location for a tied optimum and an algebraic location that no optimal path actually reaches.

## Eliminate the width, then recover it

Collect the constant and w terms separately in each line. They say P = wU and Q = wV, where

~~~text
P = 141336 − 296x − 1282y       U = 2x − 2y + 687
Q = 809700 − 876x + 792y       V = 2x + 2y + 204.
~~~

The shared w implies PV − QU = 4F, with F equal to zero and

~~~text
F(x,y) = 290x² − 1623xy − 245y² − 198825x + 274110y − 131857839.
~~~

At every allowed intersection U is positive. In fact 2NU = 1732123260 − 209874w. Thus w = P/U uniquely recovers the width. The reverse implication is equally important. If F = 0, U > 0 and 899U ≤ 1396P with P ≤ U, then w = P/U is permitted. Substitution gives P = wU, and PV = QU gives Q = wV. The point is the intersection for this width, and an optimal seam reaches it.

The denominator condition matters. At (−891/4,483/4) both U and V are zero, yet P is nonzero. The eliminated quadratic vanishes there even though no finite w can solve both equations. The [arc and inverse theorems](lean/Hyperbola.lean) retain the missing restriction.

## Why it is a hyperbola

The quadratic discriminant is (−1623)² − 4(290)(−245) = 2918329. Positive discriminant alone would still allow two crossing lines. Completing the square gives a stronger certificate. Set

~~~text
s = 580x − 1623y − 198825
t = 2918329y + 163709175.
~~~

The linear part of the change of coordinates has determinant 580 × 2918329, so the change is invertible. The curve becomes

~~~text
2918329 s² − t² = 534938164808790960.
~~~

The right side is strictly positive. This is a nondegenerate hyperbola centered at (542304780,−163709175)/2918329. The two signs of s distinguish its branches. The center is not on the curve.

Direct substitution gives F(A) = F(B) = 0 with s(A) < 0 and s(B) > 0. On the attainable arc, 2Ns = 292564519716 + 559549284w + 2095989w² > 0. Thus A is on the other branch. B belongs to the correct branch but its recovered width exceeds one. Neither is an allowable joint.

## How straight is the arc?

The endpoints correspond to w = 1 and w = 899/1396. In the units of the experiment they are approximately (844.03836646, −86.62065094) and (845.14322239, −86.16872682). The numerators and common denominators come from the [zero-margin](examples/corners.json) and [full-margin](examples/five.json) studies.

Write a width as e/d with d positive. Evaluate X,Y,Z,H with each constant multiplied by d and w replaced by e. Then N, HX = ZL + XR and HY = HL − YR are homogeneous quadratics. The bend coordinates are HX/(2N) and HY/(2N).

For three widths e/d, b/a and k/j, the determinant with the three rows (HX,HY,2N) factors as

~~~text
3689228722819248 (db−ae)(dk−je)(ak−jb).
~~~

Each factor is positive for increasing widths. Thus any three distinct positions give a genuine triangle, no matter how close together the clearances are.

The chord of the whole arc has equation

~~~text
J(x,y) = −74065550719x + 181074119525y + 78198924542211 = 0.
~~~

Let S be the Euclidean length of the vector of its first two coefficients. The signed perpendicular distance is J/S. Substitution gives

~~~text
2N J(C) = 333987753288 (d−e)(1396e−899d).
~~~

It vanishes at the ends and is positive everywhere in between. [BendTrace](lean/BendTrace.lean) proves a uniform upper bound by completing the square in d and e. At the halfway width 2295/2792 the distance is already greater than 1/8998. All the distances are less than 1/8997. The largest perpendicular deviation from the chord line is about 0.0001111419033 of a grid unit. The endpoint distance is about 1.19370935 units.

## A little past halfway

Let r be the fraction of maximum clearance, with r = 0 at the grazing end and r = 1 at full margin. Then w = 1 − 497r/1396. The numerator of the height is proportional to r(1−r). The denominator is proportional to

~~~text
A(1−r)² + B r(1−r) + C r²
A = 662236909040,  B = 1396 × 948541321,  C = 661926281058.
~~~

For 0 < r < 1 divide by r(1−r). Minimizing A(1−r)/r + B + C r/(1−r) maximizes the distance. The two variable terms have fixed product AC. Their sum reaches its minimum precisely when they agree. So the peak occurs at

~~~text
r = √A / (√A + √C) ≈ 0.5000586460922.
~~~

The formal comparison identity and a rational witness at r = 0.500059 prove that halfway is too early. The square-root expression uses the continuous argument just given. An independent rational check brackets the root between 0.5000586460922 and 0.5000586460923. The difference in heights from halfway to the peak is about 1.529 × 10⁻¹² grid units. The magnified chart plots distance against r. The actual spatial curve is the hyperbola above.

## Five points and a change of shape

The [independent reader](crosscheck.py) solves for the six coefficients up to scale by rational elimination. Five exact positions determine this hyperbola. Even taking the first five millionth-steps r = 0, 0.000001, …, 0.000004 recovers the same coefficients exactly.

A different experiment uses r = 0, 1/4, 1/2, 3/4, 1. Round both coordinates to the nearest multiple of 10⁻ᵖ grid units, then fit a conic. For p = 4, 6, 8, 9 the answers alternate ellipse, hyperbola, ellipse, hyperbola. This is a statement about those precisions and those five readings. There is no general alternating rule.

The [Lean](examples/Rounded.lean) and [Rocq](examples/Rounded.v) certificates check that every provided integer point is strictly within half a unit of its exact scaled position. No tie convention is needed. All five readings satisfy the given quadratic. A nonzero minor on the columns xy, y², x, y, 1 checks uniqueness up to scale. Translate the first row to the origin and subtract it from the other rows to obtain the four-by-four determinant used in the files. The quadratic discriminant fixes the type. The full conic determinant is nonzero, and the explicit real points rule out an empty ellipse.

## Proof scope

The paired mechanical proofs work with scaled integer coordinates and positive denominators. They check the exact rational optimum, elimination, converse, classification identities and bounds. The same formulas describe the continuous locus. The earlier optimality inequalities and their equality cases apply to real contacts, as explained in the [previous study’s continuous argument](MAP.md#continuous-interpretation). The inverse uses a strictly positive denominator and the forward formulas have N > 0. They therefore parameterize the complete closed real arc with no jumps or retracing. The passage to the real plane, the peak expression and trigonometric displays are separate from the integer kernels.

This is a geometric model of the recorded gaps. It does not determine a real plant’s developmental history.

## Unresolved

[How many digits are enough for a reliable classification?](NEXT.md)
