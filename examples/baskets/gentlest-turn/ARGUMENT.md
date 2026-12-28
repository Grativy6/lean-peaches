# A sharp angle from seven empty squares

[Inspector](index.html) · [Proof inventory](MAP.md) · [Gap table](examples/70-32.csv) · [Exact contact records](examples/corners.json)

## Set the question before choosing the corner

Two golden-angle grids of 377 sites each, overlapping by 70% of a diameter with 32° relative rotation, generated 62 empty positions under the earlier toy rule. The CSV records their midpoints rounded to thousandths of a disk radius. Use these grid units throughout. An observation at (x,y) represents the entire closed square extending half a unit in each direction. Row numbers start at zero after the header.

Let C be the common endpoint and A and B the two tips of the seam. Let a = A − C and b = B − C. The opening φ is measured between a and b. The travel turn is the smaller change in direction from −a to b, namely 180° − φ. Every feasible seven-hit configuration has a positive dot product a·b, so its opening is acute.

For an acute opening, maximizing φ is equivalent to maximizing |det(a,b)|/(a·b). This replaces trigonometry by multiplication and order. The exact free-corner answer is

~~~text
turn = 180° − atan(339815 / 187389)  ≈ 118.8742826315°
~~~

Here and below atan returns degrees. Only the final display needs floating point.

## The quartet is forced

The [pinned proof for One bend](lean/pinned/BentTrial.lean) establishes that any line hitting four of the reported squares hits exactly rows 2, 11, 22 and 57. Call that group Q. Two segments covering seven positions must therefore put Q on one arm. The other must hit at least three distinct positions outside Q. Each hit is counted once. The proof allows the assignment to be swapped.

| Row | x | y |
| ---: | ---: | ---: |
| 11 | −510 | 228 |
| 2 | −249 | 168 |
| 22 | 131 | 80 |
| 57 | 623 | −35 |

Both arms must point in the same horizontal direction **from C**. The Q arm has to span the two end squares. Unless its x direction vanishes, its corner must therefore have x ≤ −509.5 or x ≥ 622.5. A vertical Q arm plainly cannot reach both end squares. The six remaining centers with x ≤ −509 or x ≥ 622 admit no three hits on one line, as checked with the earlier strip test. The second arm must reach an interior center. This forces the same horizontal sign, even if the arm tips extend far beyond the observations.

Reverse both vectors if necessary to use a = (x,y), b = (z,w) with x,z positive. This operation preserves the dot product and determinant. Comparing opposite extremes of the closed Q squares gives the following slope interval.

~~~text
−149/640 ≤ y/x ≤ −202/873
~~~

The left endpoint comes from rows 11 and 22. The right endpoint comes from rows 2 and 57. The free-corner proof needs only the weaker upper bound −1/5.

## The second arm cannot open farther

Extend the second arm into a supporting line. The first arm starts on that line and stays on one side. Orient its normal (u,v) toward that side. For each second-arm center p and any other second-arm or Q center q, the necessary inequality is

~~~text
u(px − qx) + v(py − qy) ≤ |u| + |v|.
~~~

Each square contributes half the tolerance. This is why testing two free, unrelated lines would be too permissive for the angle question.

We prove −3 ≤ w/z ≤ 439/395. The negative bound is intentionally loose. To see how the upper bound is certified, suppose w/z > 439/395. The normal components have opposite signs and the ratio t = |v|/|u| lies in [0,395/439). Split that interval into three half-open parts at 395/1317 and 790/1317. For the excluded lower range w/z < −3, the components have the same sign and t lies in [0,1/3). Two possible normal orientations give **eight** interval tests.

For fixed signs, divide the inequality by |u|. Its left side minus its right side is affine in t. To be nonpositive anywhere on [g/r,h/r), it must be nonpositive at the closed left end **or strictly negative** at the excluded right end. This is only a necessary test. It is safe to keep extra candidates.

For each interval, first discard points that fail even against one end of Q, west or east according to the normal sign. Among the survivors, link two points only if the test succeeds in both orders. Three truly compatible hits would be pairwise linked. Each of the eight graphs has no triangle. The formal proof verifies the graphs and that absence of a triangle rules out the corresponding direction interval. It does not sample a list of angles.

## Combine both slope bounds

Write P = a·b and D = det(a,b). The main formal inequality is

~~~text
P > 0              187389 |D| ≤ 339815 P.
~~~

For example, the upper sign of the determinant follows from the exact identity

~~~text
395 (339815 P − 187389 D)
 = (439z − 395w)(187389x − 339815y) + 348746(640y + 149x)z.
~~~

Every factor on the right is nonnegative under the derived bounds. The opposite sign follows from

~~~text
339815 P + 187389 D
 = (w + 3z)(187389x + 339815y) + (−222352x − 1206834y)z > 0.
~~~

The second inequality is strict. Together these establish the positive dot product and the sharp maximum opening.

## A path that reaches the bound

Use the supporting lines

~~~text
149x + 640y = 140649/2         rows 11, 2, 22, 57
439x − 395y = 809496/2         rows 56, 54, 61.
~~~

Divide the following coordinates by 97,090.

| Point | x numerator | y numerator |
| --- | ---: | ---: |
| Tip A | −49,467,355 | 22,185,065 |
| Corner | 81,947,685 | −8,409,999 |
| Tip B | 23,253,055 | −73,642,765 |

The corner is approximately (844.0384, −86.6207). On the original scale the two disks have radius 1000 and centers (−300,0) and (300,0). The corner is outside the lens, and both endpoints and the corner are in the right disk. By convexity both segments stay in that disk. Row 11, 22, 56 and 61 contacts are at square corners. A rule requiring strict interior hits would need its own attainment argument.

Both checkers verify an exact point inside each required square, its collinearity and that it lies between the correct endpoints. They also verify equality in the angle bound. The independent clipping code checks the whole path against all 62 squares.

## Keep the original seven

Keep Q and rows 30, 39 and 50. Since the Q arm cannot reach any other center’s square, those three must be on the second arm. This time its slope is negative. Comparing rows 39 and 50 bounds it below by −166/199. The other bound needed is w/z ≤ −1/2. The greatest opening now uses the shallowest Q slope, −202/873. The two exact supporting lines are

~~~text
202x + 873y = 191657/2
166x + 199y = 202075/2.
~~~

The supplementary proofs establish P > 0 and 207259 |D| ≤ 104720 P. The corner (34567933, −2251022) divided by 52360 lies inside the overlap and attains equality. This gives

~~~text
turn = 180° − atan(104720 / 207259)  ≈ 153.1942858510°.
~~~

The earlier example turned 153.2091123627°. It was close to optimal for its particular seven.

## If the corner must stay inside the overlap

This additional implication uses a hand argument and two exact programs. It is separate from the two formal results above.

In the lens, |Cx| ≤ 700. For a corner to the left, Cy ≥ 227.5 by the descending Q line. Thus Cx > −674, since 974² + 227.5² > 1000². For an x interval [l,r] on that side, the corner’s possible height stays between

~~~text
227.5 + (−510.5 − r)/5    and    228.5 + (−509.5 − l) × 149/640.
~~~

If the first displacement is negative, the simpler lower bound 227.5 still holds. On the right, 622.5 ≤ Cx ≤ 700 and −54 ≤ Cy ≤ −34.5. The height bounds follow by extending the Q line past its contacts. The [seven rectangles](check.py) cover this region with extra room. They give necessary conditions, so an unsuccessful rectangle test excludes the corresponding corner.

There are 30,856 triples among the 58 non-Q cells. A line can touch all three in 82 of those triples. Requiring it also to touch one of the seven rectangles leaves only rows 30, 39 and 50. The Python and Rust readers check interval intersection by independent rational calculations. A rectangle projects onto an interval. A common line with a given normal exists exactly when those projection intervals share a level. It suffices to consider normals (1−t, ±t) for 0 ≤ t ≤ 1. Each comparison of two projection endpoints is a linear constraint, including vertical and horizontal cases. The Rust version instead compares bounds on the ratio of nonnegative normal components.

The surviving group still has to admit a connected seam. The fixed-seven witness supplies one, entirely within the lens. Thus the extra restriction yields the fixed-seven optimum for this field.

## Proof boundary

Lean and Rocq state the bounds and equalities for scaled integer coordinates with a common positive denominator. The continuous geometric interpretation is a mathematical reduction. A real supporting line striking rational squares can be replaced for the earlier **count** certificate by a rational line preserving those hits, as in the previous study. Normalize the normal to unit sum of absolute components. Within each sign choice and projection order the spread is affine, so its minimum occurs on an axis or where two projected centers agree. Those directions have integer representatives. This transfers the quartet and extreme-point count restrictions. No such replacement is needed or valid for optimizing the angle itself. The same-side inequalities, half-open direction test, product bounds and endpoint arguments above apply directly to real contacts. The formal files avoid trigonometric functions and real-number libraries.

The gallery is simulated. No claim about what forces a biological closure is made.

## Unresolved

[What if a corner touch no longer counts?](NEXT.md)
