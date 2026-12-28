# What survives all 49 readings?

[Experiment](index.html) · [Result](README.md) · [Formal route](MAP.md)

## Fix the question

The bend is the intersection of two arms on the simulated sunflower seam. At tick i take r = i/48 of the maximum clearance, including both endpoints. One coordinate unit is one thousandth of a disk radius. In the original axes y increases down the page.

~~~text
w = 1 − 497r/1396
X = 641 − w       Y = 148 + w       Z = 396 − w       H = 438 + w
L = 308X − 379Y   J = 874H + 1078Z  N = XH + YZ
(x,y) = ((ZL + XJ)/(2N), (HL − YJ)/(2N)).
~~~

Each printed coordinate at n decimal places stands for a closed interval of radius 1/(2·10ⁿ). A conic fits a schedule if it meets every reported square. The points witnessing the meetings can depend on the conic.

With 13 or 17 equally spaced readings, taking every fourth or third tick gives 25 distinct readings in all. The first ellipse below fits all 25 at eleven places. It misses four of the remaining 24.

## The two rivals

The parent H₀ has coefficients (290, −1623, −245, −198825, 274110, −131857839) in the order x², xy, y², x, y, 1. To reproduce both ellipses, use

~~~text
U = (1000000(y + 86.3949) − 409034(x − 844.59)) / 120
V = 2(x − 844.59)
E = 1000000 H₀ + aU² + bUV + cU + dV + e.
~~~

Choose e separately in each row so that E vanishes at the anchor in that row.

| Curve | a | b | c | d | Anchor |
| --- | ---: | ---: | ---: | ---: | --- |
| First | −27 | 12 | −20 | 8 | (844.590465733440, −86.394703248041) |
| Replacement | −51/2 | 9 | −75/4 | 7 | (844.590465733444, −86.394703248038) |

These coefficients came from a search near the tangent to the arc. The [exact reconstruction](data.py) multiplies each polynomial by a positive common factor to get primitive integer coefficients. Both discriminants are negative, both homogeneous determinants are nonzero and both have real points.

The [ledger](examples/ledger.json) gives the witness triples (X,Y,T) for positions (X/T,Y/T). Tick 24 uses the anchor. At every other accepted tick, a secant from the anchor A in direction v = (10¹⁹,j) has second point A − ((∇E(A) · v) / Q(v)) v, where Q is the homogeneous quadratic part. This is a way to get exact points on the curve without square roots. Different choices of j from the earlier study can mark different points on the very same ellipse.

Both provers check incidence and shared reports by integer cross-products. The first ellipse has witnesses strictly inside 45 eleven-place squares. One fixed set of 49 replacement points fits all reports at every precision from zero through eleven, checked separately.

## Four complete exclusions

A failed secant search would leave an open question. Here is how to rule out **all** possible points of the first ellipse in a box.

Use the first ellipse’s homogeneous polynomial F(X,Y,T) with coefficients A,B,C,D,E,G. Set T = 2·10¹¹ and take the upper-right corner (x,y) in these units. Every possible point in the box is (x−u,y+v) with 0 ≤ u,v ≤ 2. Define

~~~text
P = 2Ax + B(y+2) + DT
Q = 2Cy + Bx + ET
F(x−u,y+v,T) = F(x,y,T) − Pu + Qv + Au² + Cv² + Bu(2−v).
~~~

The exact integer tests give A,B,C < 0. At ticks **17, 19, 46, 47** the corner value is strictly negative, P is positive and Q negative. Every correction on the right is nonpositive. This proves strict exclusion at every point, including the boundary. The [independent gradient test](results/Agreement.txt) verifies the maximizing corner from the extrema of the two affine derivatives.

## Two different minima

Among the 24 unused positions, 20 still admit the first ellipse. A choice of 20 can miss every exclusion. Any 21 distinct additions must catch at least one. With the right to choose, even one is enough.

By contrast every subset of the complete grid admits the replacement at eleven or fewer places. Once the five quarter readings are present, their earlier proof excludes every nonhyperbolic candidate at twelve places or more. The true arc fits at every precision. Thus the threshold is exactly twelve throughout this family.

There are 2⁴⁴ subsets with all five anchors. Exactly 2⁴⁰ avoid the four forbidden ticks. If we start with the original 25, the counts are 2²⁴ and 2²⁰. These are counts of unordered include-or-skip choices. No probability law on observers is assumed. The script also checks them by a recurrence tracking live and excluded schedules by size.

This result covers a specified grid. Five freely chosen times on the same arc can force a hyperbola at ten places.
