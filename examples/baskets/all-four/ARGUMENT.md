# Four ellipses and a narrow band

[Toggle readings](index.html) · [Proof map](MAP.md) · [Observation rule](README.md)

## The negative cases

Through seven decimal places on the event clock, one earlier ellipse fits the full record. With at most two x changes, a straight line works at any precision. The true y motion can be retained exactly, and a positive affine copy of it can be made to hit the two x targets.

For eight through eleven places we give a different ellipse for each missing y change. Coordinates below are shifted by (−844,+87). Use (P/H,Q/H), with coefficients in ascending powers of normalized clearance t.

| Row | Constant | Linear | Quadratic |
|---|---:|---:|---:|
| P | 38366464107000 | 1103468977938000 | -784083424000 |
| H | 1000000000000000 | -1900000000000 | 956713920 |
| Q without Y1 | 379349185042719 | 451145368823284 | -800029177624 |
| Q without Y2 | 379349110356651 | 451145584585790 | -800181219730 |
| Q without Y3 | 379349090860541 | 451145733051293 | -800333253300 |
| Q without Y4 | 379349081884363 | 451145814231116 | -800485278299 |

The first two rows are common to all four. The candidate keeps increasing in both coordinates. Its image determinant is nonzero and H has negative discriminant. For each retained threshold, a pair of strict polynomial signs places both crossing times in the same eleven-place cell. A finite containment check proves that these specific cells also give matching stamps at eight, nine and ten places. Each ellipse differs on the one omitted label. A record missing several y changes can use any one of the corresponding witnesses.

## How all triples work

The earlier four-y proof forces the denominator discriminant to be positive. A degenerate line could still have such a denominator. To exclude it, write w = 20(x−844), z = 10⁸(y+87) in terms of the original axes. The x thresholds have w equal to 1,3,…,21. The following quadratic is a convenient separating curve.

~~~text
g(w) = 36363880 + 2047489w − 98w²
~~~

For each retained x change, z is strictly within 190 of g(w). To see why, use the exact time interval of that change. The four y readings constrain the possible y numerators and denominators by linear inequalities. The [band proof](lean/BandTable.lean) checks the lower bound at the first end of each interval and the upper bound at the other end. Monotonicity transfers both bounds to the actual crossing. The same windows cover every finer time precision.

For any three thresholds a<b<c the middle height of g exceeds the straight chord by 98(b−a)(c−b). Both gaps are at least two. Moving the middle down by 190 and the endpoints up by 190 still leaves at least

~~~text
98 × 2 × 2 − 2 × 190 = 12.
~~~

These are scaled height units. Thus every triple rules out a straight line. The signed area factorization transfers that nonzero area to the coefficient matrix of the rival. A positive denominator discriminant and nonzero matrix determinant give the proper hyperbola.

## Count

The rule leaves all x subsets other than sizes zero, one and two. This gives 2¹¹ − 1 − 11 − 55 = 1,981. Exactly C(11,3) = 165 work with the minimum of seven changes. No winning selection is safe against every single erasure at these four precisions. An adversary can drop one y.

The proofs certify the rule for arbitrary subsets. The finite reader additionally classifies every mask at each precision from zero to eleven. A claim about still finer precision needs a new argument for the missing y case.
