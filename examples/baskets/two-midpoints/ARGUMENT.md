# Two midpoints and one moving joint

[Try it](index.html) · [Read the result](README.md) · [Replay and theorem index](MAP.md)

## Every margin

Start with the [same 62 recorded vacancies](examples/70-32.csv), numbered from zero after the header. They come from two simulated golden-angle grids with 377 sites each, 70% overlap and 32° relative rotation. One grid unit is 0.001 of the disk radius. A recorded center represents its closed unit square. Requiring clearance c at one contact per gap leaves a smaller closed square of side w = 1 − 2c. The earlier [width bound](lean/pinned/Clearance.lean) requires 899/1396 ≤ w ≤ 1.

A bend consists of two nonzero finite segments sharing a common endpoint C. We can choose C freely. Count distinct rows once. The angle between the two rays from C is the opening. Walking in on one segment and out on the other costs its supplement, so straight continuation would cost zero. Write P for the dot product and D for the signed determinant of the two vectors from C to the tips. The [previous angle proof](lean/pinned/GentleTurn.lean) guarantees P > 0 for every seven-hit bend. Maximizing the opening tangent |D|/P minimizes the turn.

## The identities of the winners

Enlarge the usable squares back to unit size, keeping the actual segments fixed. By the [four-hit certificate](lean/pinned/BentTrial.lean), one arm must reach exactly rows 11, 2, 22 and 57. The second must serve three others. Both vectors from C have the same nonzero horizontal sign. Reverse both vectors together for the angle calculation, giving (x,y) and (z,h) with x,z positive. The earlier direction bound gives

~~~text
−149/640 ≤ y/x ≤ −1/5,        −3 ≤ h/z ≤ 439/395.
~~~

Suppose the opening tangent is at least 9/5. For s = −y/x and m = h/z the signed ratio is (m+s)/(1−sm). It is increasing in each argument on the admitted region. The negative branch has magnitude at most (3−1/5)/(1+3/5) = 7/4. On the positive branch even s = 149/640 cannot reach 9/5 unless m > 100/91. The proof uses integer products throughout. Consequently t = 1/m belongs to [899/1000, 910/1000).

For an oriented normal ±(1,−t), every ordered pair of hit centers on the second line passes a unit-width projection comparison. On the positive orientation that inequality is

~~~text
(px − qx − 1) + t (qy − py − 1) ≤ 0.
~~~

The three hits must pass the comparison in both orders. An affine quantity can be nonpositive somewhere in this interval only if it is nonpositive at the left endpoint or strictly negative at the right. The test permits different pairs to use different values of t. This can keep extra candidates without excluding a feasible one.

The first arm is entirely on one side of the second line, since it starts on that line. Orient the normal toward the first arm. A second-arm center must then pass the one-way comparison against the first arm’s contacts. Testing just the west or east endpoint cell, according to orientation, suffices here.

[SevenGate](lean/SevenGate.lean) checks both orientations. Delete 56, 54 or 61 in turn from the resulting graph. Each deletion leaves no triangle of compatible hits. Thus the second trio is forced. The union of the selected mask with this seven has at most seven hits, and each has at least seven. They coincide on every row in the report. This rules out a tie by a different seven, including cases where the original claim assigned hits to the two arms in another order.

## Why 17 almost wins

The [independent screen](crosscheck.py) examines all 30,856 triples outside the first quartet. Without the joint-side test two triples pass, (54,56,61) and (17,23,51). The second triple even admits one actual supporting line

~~~text
385x − 348y = 86352.
~~~

It goes through the centers of 23 and 51. Its distance from 17 in the maximum-coordinate norm is 49/733, inside the permitted square even at maximum clearance. But the signed residuals at rows 11 and 57 are −362046 and +165683. Unit boxes can alter either value by at most 733/2. Those two contacts must stay on opposite sides. A finite first arm starting on that line cannot reach both. The graph proof handles other competitive placements as well.

## A limit from four corners

On the first arm take contacts in 11 and 22 in order of increasing x. Their displacement has the form (x,−y), with x ≥ X = 641−w and 0 < y ≤ Y = 148+w. The analogous end contacts of the blue trio, 56 and 61, have displacement (z,h), with z ≥ Z = 396−w and 0 < h ≤ H = 438+w. Both horizontal displacements are positive. Define

~~~text
N = XH + YZ = 339366 + 451w − 2w²
K = XZ − YH = 189012 − 1623w.
~~~

K is positive, and 5N > 9K throughout the allowed range. Every candidate below the 9/5 threshold has therefore already lost. For a competitor at or above the threshold the four named contacts are available. The exact comparison is

~~~text
N(xz−yh) − K(xh+yz)
  = (Yx−Xy)(Zz+Hh) + (Hz−Zh)(Xx+Yy) ≥ 0.
~~~

Each term on the right is nonnegative by the four displacement bounds. Equality needs all four extreme displacements. Collinearity transfers the ratio between contact vectors back to the actual vectors from C. [PivotBound](lean/PivotBound.lean) checks the argument, including the sign of the determinant. Thus |D|/P ≤ N/K. Substituting w = 1 − 2c gives

~~~text
T(c) = (339815 − 894c − 8c²) / (187389 + 3246c).
~~~

The minimum travel turn is 180° − arctan T(c), with the arctangent taken in degrees.

## Two fixed midpoints

Take opposite corners in each pair. Rows 11 and 22 have offsets (+w/2,+w/2) and (−w/2,−w/2). Rows 56 and 61 have offsets (+w/2,−w/2) and (−w/2,+w/2). The offsets cancel in the midpoints. Hence these two points do not move as the squares shrink.

| Pair | Fixed midpoint | Normal | Equation |
| --- | --- | --- | --- |
| 11 and 22 | (−189.5,154) | (Y,X) | 2(Yx + Xy) = 308X − 379Y |
| 56 and 61 | (437,−539) | (H,−Z) | 2(Hx − Zy) = 874H + 1078Z |

Here y increases down the page. Put L = 308X − 379Y and B = 874H + 1078Z. Their unique intersection is

~~~text
C = ((ZL + XB)/(2N), (HL − YB)/(2N)).
~~~

It has 700 < Cx < 900. That places it to the right of every required box and outside the shared lens. From C we can take the vectors 5(−X,Y) and 5(−Z,−H). Both segments extend far enough left. Shorter tips past the last contacts give the same directions and angle.

[MovingJoint](lean/MovingJoint.lean) clears denominators to check all seven contacts exactly. For the remaining three cells the signed offsets are (j,j) in rows 2 and 57, and (j,−j) in 54.

| Row | 2 × 658026 × j | Relation to w/2 |
| --- | --- | --- |
| 2 | 122598w − 280224 | Strictly inside |
| 57 | 1499532 − 1670502w | Equality in magnitude exactly at 899/1396 |
| 54 | 246168w − 94680 | Strictly inside |

The joint, line coefficients and contacts are given by one set of expressions for every feasible width. The proof checks collinearity, both coordinate ranges, positive scale and the resulting angle. Equality is attained, including at both endpoints.

## Real margins

The paired statements treat arbitrary integer ratios, including unreduced inputs. Scale changes cancel by homogeneity. The final module also proves a result for every nonempty family W of admissible rational widths. If the opening tangent must be at least n/k with k positive, the following tests are equivalent.

1. At every width in W some seven can achieve the demand.
2. At every width in W the named seven can achieve the demand.
3. At every width in W the formula N/K is at least n/k.

Only the named set can pass all demands achievable throughout W. In particular the demand 9/5 works throughout, which forces its identity. The quantified form allows the bend to move with width. It imposes no fixed joint across the family.

For a real width w, use all rational widths from w through 1 as W. For two admissible rational widths u < v, [SecantLaw](lean/TwoMidpoints.lean) gives

~~~text
(v−u)/56 < Twidth(v) − Twidth(u) < (v−u)/55,
where Twidth(w) = (339366 + 451w − 2w²)/(189012 − 1623w).
~~~

Every rational lower and upper bracket around w gives the corresponding bracket on attainable tangent tests. Its length tends to zero. This yields an exact order description of the real value, including equality when the tangent is rational. The margin version has twice these rates in absolute value because w = 1 − 2c. These estimates are for tangents.

The following connection to the ordinary real plane is a written argument. At w < 1, a hypothetical real seven-hit seam strictly better than the formula would remain better after a sufficiently small enlargement to a rational width and rational approximation of the joint and tips. Each of the seven contacts has a parameter in [0,1] on an arm. Approximate those parameters along with the endpoints. Enlarging first gives strict space for every approximation. The nonzero arms, positive dot product and strict improvement persist by continuity. This contradicts the rational result. The same approximation excludes a different winning seven because the optimum is strictly above the 9/5 threshold.

At w = 1, one can use the direct inequalities instead of enlarging beyond the domain. The earlier count certificates extend to real lines because, at fixed signs, normalizing the sum of absolute components to one turns the unit-square projection test into finitely many rational linear inequalities in one parameter. A nonempty closed interval with rational endpoints contains a rational parameter, and the common level then has a rational choice. Only the count uses that replacement. The common-side argument, interval comparisons and displacement inequalities apply to actual real directions without changing them. In all cases the explicit midpoint construction is continuous with a strictly positive denominator. Its finite segment conditions are closed and its arm lengths stay positive, so it also attains the bound for irrational widths.

The paired files use integer arithmetic and rational comparison tests. Trigonometric conversion and biological interpretation lie outside them.

## Unresolved

[How much more turn does a different seven cost?](NEXT.md)
