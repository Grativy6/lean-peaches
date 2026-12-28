# When do five rounding squares force the type?

[Explore](index.html) · [Proof map](MAP.md) · [Read the result](README.md)

## What the reader knows

Keep the original five observations at fractions 0, 1/4, 1/2, 3/4 and 1 of the maximum clearance. If the reader already knew the original conic equation, the type would be known in advance. Here the reader receives only the five rounded points. A candidate may choose any one point per closed, axis-aligned rounding square, independently. A guarantee must cover all ten coordinates simultaneously. The fitted equation must be unique up to multiplication by a nonzero constant and describe a nondegenerate hyperbola.

Coordinates use the earlier grid, with one unit equal to one thousandth of a simulated disk radius. At p decimal places the square side is 10⁻ᵖ grid units. All input verifications use rational arithmetic.

## Recover the five observations

For j from 0 through 4 the earlier two-pivot construction uses the width w = (5584 − 497j)/5584. Put

~~~text
X = 641 − w       Y = 148 + w       Z = 396 − w      H = 438 + w
L = 308X − 379Y   B = 874H + 1078Z   N = XH + YZ
(x,y) = ((ZL + XB)/(2N), (HL − YB)/(2N)).
~~~

[Reports in Lean](lean/Reports.lean) and [Reports in Rocq](rocq/Reports.v) clear denominators before rounding. The five twelve-place centers, with the order preserved, are

| Point | Clearance fraction | x | y |
| --- | ---: | ---: | ---: |
| P | 0 | 844.038366464105 | −86.620650942425 |
| Q | 1/4 | 844.314333993230 | −86.507680669777 |
| R | 1/2 | 844.590465733441 | −86.394703248038 |
| S | 3/4 | 844.866761819778 | −86.281718643075 |
| T | 1 | 845.143222387436 | −86.168726820737 |

## One witness pair rules out every coarser precision

Use these two alternatives. All coordinates are listed in grid units.

| Point | Shared x | y in the hyperbola fit | y in the ellipse fit |
| --- | ---: | ---: | ---: |
| P | 844.038366464110 | −86.620650942420 | −86.620650942420 |
| Q | 844.314333993230 | −86.507680669780 | −86.507680669780 |
| R | 844.590465733440 | −86.394703248043 | −86.394703248044 |
| S | 844.866761819780 | −86.281718643070 | −86.281718643070 |
| T | 845.143222387440 | −86.168726820740 | −86.168726820740 |

The coarse report theorem checks every p from 0 through 11 against the exact original input. For each coordinate and each alternative the distance from the same reported center is strictly less than half a last place. Even the edges are unnecessary for this obstruction. The two alternatives need not belong to the twelve-place report.

For each alternative, both provers check the five incidences, a nonzero rank minor, a nonzero conic determinant and opposite signs of the discriminant. No arbitrary claim of uncertainty is needed. There are two explicit possibilities.

## Why the interior is safe

Scale all coordinates by 10¹². Use a box extending one unit to either side of each of the five twelve-place centers. This relaxation doubles the reported side, so each coordinate ranges independently over an interval of length two.

Write [A,B,C] for the signed double area of a triangle, with the ordinary coordinate determinant. Put Tᵢⱼₖ = −[i,j,k] for indices in increasing sample order. The interval proof establishes strict signs for the triangles it needs. Define

~~~text
u = T₀₂₄ T₁₂₃
v = T₀₁₂ T₂₃₄
F(z) = u [P,Q,z][T,S,z] + v [P,T,z][Q,S,z].
~~~

This construction uses two ways to pair four points into lines. Each product vanishes at P, Q, S and T. At the fifth point R the two terms cancel. This gives a conic through all five, with coefficients depending on the actual points selected in the boxes.

For increasing indices i,j write dyᵢⱼ = yⱼ − yᵢ and kᵢⱼ = (xⱼ − xᵢ) − dyᵢⱼ. Let Q₂ be the homogeneous quadratic part of F. Two of its readings are

~~~text
Q₂(1,0) = v dy₀₄ dy₁₃ − u dy₀₁ dy₃₄
Q₂(1,1) = v k₀₄  k₁₃  − u k₀₁  k₃₄.
~~~

To bound a difference, subtract the upper endpoint of the second interval from the lower of the first, and conversely for the upper bound. Multiply lower endpoints and upper endpoints only after proving the inputs are nonnegative. For a triangle use the difference of two products of consecutive coordinate differences,

~~~text
Tᵢⱼₖ = (xₖ − xⱼ)(yⱼ − yᵢ) − (xⱼ − xᵢ)(yₖ − yⱼ).
~~~

This avoids subtracting huge products of absolute positions. Ignoring correlations when combining intervals can weaken a bound. It cannot exclude an actual placement. Even with this extra freedom [the exact endpoints](results/Execution.txt) give Q₂(1,0) < 0 and Q₂(1,1) > 0 throughout the enlarged boxes.

Write F, in coordinates with origin P, as Ax² + Bxy + Cy² + Dx + Ey. There is no constant term. We have A < 0 and A+B+C > 0. The identity

~~~text
B² − 4AC = (B + 2A)² − 4A(A+B+C)
~~~

proves a strictly positive discriminant. The sign of C by itself need not stay fixed. Comparing the horizontal direction with the diagonal is what makes these interval bounds succeed.

## A proper conic and a unique equation

Positive discriminant alone could also describe two intersecting lines. In our normalization the determinant test factors exactly as

~~~text
AE² − BDE + CD² = u v T₀₁₄ T₀₁₃ T₀₃₄ T₁₃₄ (u + v) > 0.
~~~

The left side is −4 times the determinant of the symmetric conic matrix. Every factor on the right is strictly positive by the interval proof. This excludes degeneracy.

For uniqueness translate P to the origin. Form the four rows (xy, y², x, y) from Q, R, S and T in these translated coordinates. Their determinant equals A, hence is nonzero. Both provers also expand the determinant with each column replaced to show that a candidate with zero x² coefficient must be identically zero. For any second fit, multiply its coefficients by A and subtract the original coefficients times the candidate’s leading coefficient. The difference has zero leading term and vanishes at every point. All remaining coefficients therefore vanish. This is the proportionality theorem.

## Why finer rounding cannot undo the guarantee

The twelve-place centers are exact nearest-integer roundings after scaling by 10¹². For a finer observation let g be the increase in scale. The proof works for every positive integer g, including g = 10ᵏ.

At g = 1 the reported center is unique. Every candidate is at most 1/2 from it. At g ≥ 2, the exact original coordinate is strictly less than 1/2 from the twelve-place center. Rounding at the new scale costs at most 1/(2g), and moving anywhere in that new interval costs another 1/(2g). Consequently the total displacement is strictly less than 1/2 + 1/g ≤ 1. The enlarged envelope therefore covers every finer rounding square. No nesting assumption enters the proof.

## The separate corner experiment

Four possible corners at each of five points give 4⁵ = 1,024 placements. At eleven places 667 yield hyperbolas and 357 yield ellipses. At twelve all 1,024 are hyperbolas. The corner counts are an illustration. The proof covers the interiors by the ordered-ring inequalities above.

## Unresolved

[What if we choose the times before the readings are taken?](NEXT.md)
