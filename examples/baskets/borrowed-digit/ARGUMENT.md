# When one more digit gives an answer back

[Try the experiment](index.html) · [Reading guide](README.md) · [Formal statements](MAP.md)

## The question and the answer

A designer can use the true arc to plan five measurements. A reader receives only their rounded coordinates. We want every choice of five points from the five squares to determine a unique nondegenerate hyperbola. Uniqueness is per choice. Different choices may give different hyperbolas. If the reader already assumed the generating equation, identifying the type would be automatic.

The new schedule uses a finer time grid than the earlier thousand-tick study and moves both endpoints inward. The original question permits choosing all five times anywhere on the arc. A ten-place result on the thousand-tick grid, or one with both endpoints required, would be a separate claim.

## Reproducing the times

Take tick i in 0 through 10000 and r = i/10000. The maximum clearance is 497/2792. The two arms still pivot through (−189.5,154) and (437,−539). Exact joint coordinates in the axes of the original simulation are given by

~~~text
w = 1 − (497/1396)r
X = 641 − w       Y = 148 + w       Z = 396 − w       H = 438 + w
L = 308X − 379Y   J = 874H + 1078Z  N = XH + YZ
(x,y) = ((ZL + XJ)/(2N), (HL − YJ)/(2N)).
~~~

To find a schedule we placed five search windows near the ends, the middle, and the two interior quarter-turn projections of a semicircle. The integer centers were 0, 1464, 5000, 8536 and 10000. Search 312 ticks each way, clipped to the available interval. Let a and b be the signed errors true value minus nearest report, in ten-place grid steps. In window j starting at j = 0, maximize (−1)ʲ(29a − 71b). The projection is nearly normal to the chord. Alternating its sign puts most of each square on a chosen side of the arc. This is a heuristic for finding the times. The proof uses only the resulting times.

| Tick | x to ten places | y to ten places | y to eleven places |
| --- | ---: | ---: | ---: |
| 58 | 844.0447670511 | -86.6180301128 | -86.61803011285 |
| 1724 | 844.2286561037 | -86.5427474060 | -86.54274740595 |
| 5234 | 844.6163200735 | -86.3841281942 | -86.38412819425 |
| 8281 | 844.9531104290 | -86.2464207746 | -86.24642077455 |
| 9942 | 845.1368066375 | -86.1713483130 | -86.17134831305 |

Both languages check the ten-place reports directly against the rational coordinates with strict integer inequalities. The nearest centers are unique, and possible points still include every boundary.

## Sixteen pieces cover the interior

Write [A,B,C] for the signed double area of the corresponding triangle. Let Tᵢⱼₖ = −[i,j,k] with points numbered in order P,Q,R,S,T. All the triangle factors used below are strictly positive throughout their boxes. Set

~~~text
u = T₀₂₄ T₁₂₃
v = T₀₁₂ T₂₃₄
F(z) = u [P,Q,z][T,S,z] + v [P,T,z][Q,S,z].
~~~

Each product of lines vanishes on four of the five points. The two terms cancel at the fifth. This gives an explicit conic through the chosen points. Translate P to the origin and write the polynomial as Ax² + Bxy + Cy² + Dx + Ey.

Let dxᵢⱼ, dyᵢⱼ denote coordinate differences and set kᵢⱼ = 5dyᵢⱼ − 2dxᵢⱼ. Check two directions of the quadratic part Q.

~~~text
A = Q(1,0) = v dy₀₄ dy₁₃ − u dy₀₁ dy₃₄
Q(5,2) = 25A + 10B + 4C = v k₀₄ k₁₃ − u k₀₁ k₃₄.
~~~

At ten places multiply coordinates by 16 × 10¹⁰. Each interval then has integral center and radius 8. The horizontal upper bound comes out positive if we simply bound every product over the entire box. The repeated factors in this formula make the estimate too loose.

The proof divides just the first and last squares. At each internal node split a coordinate at a chosen integer. Each half includes the cut. The tree has **15 splits and 16 leaves**, with all three interior readings entirely free in every leaf. The [search script](data.py) selects the split with the best worst horizontal upper bound, then the best other bound. Both proofs check coverage by induction on the stored tree. The split locations need no optimality property.

In every leaf, bound differences by subtracting opposite endpoints. Check positive lower bounds before multiplying. In particular use

~~~text
Tᵢⱼₖ = dxⱼₖ dyᵢⱼ − dxᵢⱼ dyⱼₖ.
~~~

The [bounds](results/Agreement.txt) give A < 0 and Q(5,2) > 0 simultaneously. Consequently

~~~text
B² − 4AC = (B + 5A)² − A Q(5,2) > 0.
AE² − BDE + CD² = u v T₀₁₄ T₀₁₃ T₀₃₄ T₁₃₄ (u + v) > 0.
~~~

The second expression is a nonzero multiple of the homogeneous determinant, so the conic is proper. A four-column minor on xy, y², x, y for the translated rows Q,R,S,T equals A. Every other solution is proportional by the explicit kernel identity in the two proofs. The scale factors undo by uniform dilation.

## A witness one trillionth apart

For the original five eleven-place centers, first express their coordinates in units of 10⁻¹². Add (2,−2), (−2,2), (2,−2), (−2,2), (2,−2) in order. This gives a hyperbola. Reduce just the third y by one such unit. This gives an ellipse. The two real fits are proper and the same two point sets lie strictly inside every report from zero through nine as well as eleven.

The third y at ten places is −86.3841281942. Its lower edge is −86.384128194250, exactly the next report’s center. At eleven places the interval reaches −86.384128194255. Both −86.384128194252 and −86.384128194253 fit inside that extension. At twelve places they fall outside again.

For twelve places the proof checks a larger radius of **one** grid step around the exact twelve-place centers. At twelve the actual radius is half a step. For every finer report the true value is strictly within half a step of the original center, and the new center and new point together can move by at most a tenth of the old step from the true value. The enlarged enclosure works uniformly. This argument avoids any nesting assumption.

A reader who keeps the ten-place slip can intersect it with every subsequent report. An intersection is a subset of the original five squares, so every surviving selection keeps its guarantee.

## Evidence boundaries

The [corner labels](results/Execution.txt) are separate checks of all 4⁵ extreme choices. A single ellipse contradicts a universal claim. Even all 1,024 hyperbolas cannot by themselves certify the interior. Lean and Rocq address that gap with the tree and interval proof.

No measurement of a real plant enters the result. The printed coordinates, square uncertainty, independent axes, exact schedule and units are part of the question.
