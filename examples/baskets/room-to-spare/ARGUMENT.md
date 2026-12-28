# Where the clearance runs out

[Experiment](index.html) · [Input positions](examples/70-32.csv) · [Exact witnesses](examples/clearance.json) · [Verification](MAP.md)

## From a corner to a margin

The original toy records the midpoint of each close pair from two golden-angle grids. This study fixes the resulting 62 positions. The question is about those measurements under a one-bend geometric model. We do not infer how a real sunflower developed.

For a unit square with center p and a contact z define

~~~text
clearance(p,z) = 1/2 − max(|zx − px|, |zy − py|).
~~~

A demand c is equivalent to intersecting the concentric closed square of side w = 1 − 2c. A positive margin is stronger than banning just the four original corners. It also excludes all contacts confined to an original edge.

The observer gets the same hidden-axis problem as before. Both finite, straight arms, their common endpoint, the direction of each arm and the seven targets may all be chosen. One distinct vacancy counts once. We also separately keep each of the two previously studied sets of seven fixed.

## Why the same four gaps keep returning

The earlier [one-bend result](lean/pinned/OneBend.lean) and its [field certificate](lean/pinned/BentTrial.lean) show that any line reaching four unit squares must reach precisely rows 2, 11, 22 and 57. The numbering starts at zero after the header of the CSV.

Shrink the squares and extend the two arms to entire supporting lines. Any contacts that remain also fit at the original size. If seven different gaps are reached, one line has to reach at least four. It is forced to carry the quartet. The other line must account for the remaining three. This step does not impose the joint yet, so the upper bound even applies to two independent lines.

## The triangle that fixes the price

Use three of the four mandatory centers.

| Row | x | y | Offset of the forced contact at the limit |
| ---: | ---: | ---: | --- |
| 11 | −510 | 228 | (+899/2792, +899/2792) |
| 22 | 131 | 80 | (−899/2792, −899/2792) |
| 57 | 623 | −35 | (+899/2792, +899/2792) |

Take a line with nonzero normal (u,v) and write N = |u| + |v|. Project any square of side w onto this normal. Its projected interval has width wN. If the same line hits all three squares, the three projected centers must fit within that width.

Subtract row 11 from row 22 and row 57 from row 22. The corresponding projection differences are

~~~text
A = 641u − 148v
B = −492u + 115v.
~~~

Both absolute values must be at most wN. Whenever u and v have the same sign, the useful cancellation is

~~~text
607 A + 789 B = 899 (u + v).
~~~

Thus 1396 wN ≥ 899 N. For opposite signs, |A| alone is at least 148 N, already much too large. The common positive factor N cancels. The minimum side is therefore at least 899/1396 and the maximum edge margin is at most

~~~text
(1 − 899/1396) / 2 = 497/2792.
~~~

This also explains the numbers geometrically. The absolute determinant of the two triangle edges is 899, and the longest edge in the sum-of-coordinate-distances metric has length 1133 + 263 = 1396.

Equality forces A and B to saturate together. The normal must obey 1133u = 263v. With both components nonzero, the extremal projections are reached only at corners. The [supplementary Lean](examples/ThreeCorners.lean) and [Rocq](examples/ThreeCorners.v) theorems prove the signed contact offsets for any collinear witnesses in these three cells at that width. The resulting line is

~~~text
263x + 1133y = 124643.5.
~~~

Row 2 has projected center 124857 and still fits, with space to spare. Under the signed coordinate convention used in the drawing, positive y points downward.

## One connected seam actually attains it

All the coordinates in this table are integer numerators. Divide every coordinate by 2792.

| Role | x numerator | y numerator |
| --- | ---: | ---: |
| First endpoint | −1423021 | 637475 |
| Shared corner | 2360066 | −240682 |
| Second endpoint | 667818 | −2116870 |

The first arm reaches rows 11, 2, 22 and 57. The second reaches rows 56, 54 and 61. These are precisely the seven from the unrestricted optimum in [The gentlest turn](lean/pinned/GentleTurn.lean). The three active contacts on the first arm fix the price. The other four positions each admit more clearance.

The [coordinate record](examples/clearance.json) includes a point of contact in each square. The proofs check both coordinates, collinearity, the finite endpoints, one shared joint and a nonzero area determinant. The physical corner lies outside the overlap lens. This is allowed under the free-corner rule. The entire construction is in the right disk.

## What if the other three cannot change?

The first witness from One bend used rows 30, 39 and 50 instead of rows 56, 54 and 61. The first arm has to spend all four slots on the quartet. Hence the second arm must hit these three. Their limit is stricter.

Subtract row 39 from row 30 and row 50 from row 39. The projection differences are

~~~text
C = −270u + 227v
D = −200u + 165v
365 C − 497 D = 850 (u + v).
~~~

Again the opposite-sign case is ruled out immediately by the first difference. This time the side must be at least 850/862 = 425/431. The maximum margin is 3/431, about 0.69606% of a side. The second line is 196x + 235y = 119301.5. A joined witness uses corner (569248, −37169) divided by 862. All three vertices lie in the shared lens.

## Exactly what is certified?

The data-independent definitions use a positive integer scale d and a nonnegative integer e ≤ d. Locations have integer numerators over d. The allowed square side is e/d. For a rational demand n/k with k positive the weak price test is

~~~text
2 n d + k e ≤ k d.
~~~

The strict version uses <. Both are tested with exact arithmetic. The formal theorems quantify over all such demands and scales. The projection bound above uses only real inequalities, and both maxima have explicit rational witnesses. This supplies the same interpretation for intermediate real demands without asking a proof checker to evaluate trigonometry.

The minimum-turn and maximum-clearance objectives are different. If a nonstraight seam already had positive clearance at each selected contact, a sufficiently small rotation of one arm toward the straight continuation would preserve those interior contacts and reduce the turn. This continuity observation explains why the original minimum-turn example is delicate. It is a written argument.

## Between the two endpoints

The explorer interpolates the coefficients of the two supporting lines after normalizing each by N and orienting the y coefficient positive. Within each arm the normal components keep the same signs. The normalized residual at a fixed center varies affinely with the slider. A contact attaining the least maximum-coordinate displacement is found by shifting both coordinates by the signed residual along the signs of the normal. The illustration may extend the tips to keep the contacts on the finite arms.

The independent reader checks both paths at 1,001 settings per group using rational arithmetic, including the joint and allowed widths. Above the limit the example holds its position while the test tightens. A failed drawing alone cannot establish impossibility. The upper bound handles other angles, placements and choices of seven. Decimal angle values are descriptive.

## Unresolved

[The next optimization](NEXT.md) concerns the cheapest turn compatible with a particular clearance.
