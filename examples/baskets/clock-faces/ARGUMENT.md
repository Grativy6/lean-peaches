# A slanted line and a faraway sign

[Clock](index.html) · [Files](MAP.md) · [Replay](README.md)

## What is observed

Time t is normalized clearance in [0,1]. For small coefficients we translate the point to (x−844,y+87). We keep the original orientation and units. The reference and the rival each use three polynomials P,Q,H, in increasing powers of t. Their positions are (P/H,Q/H). The verifier requires H positive and both coordinates strictly increasing on [0,1].

| Path | Row | Constant | Linear | Quadratic |
|---|---|---:|---:|---:|
| Reference | P | 50815377200 | 1461588522072 | 1053987403 |
| | Q | 502437894672 | 598250497992 | −205264479 |
| | H | 1324473818080 | −620267928 | −988036 |
| Rival | P | 3836648 | 110346489 | −89375 |
| | Q | 37934910 | 45110760 | −84490 |
| | H | 100000000 | −200000 | 150 |

Tenths change at the eleven x thresholds 1,3,…,21 divided by 20, and four y thresholds 9,11,13,15 divided by 20. For a threshold w/20 there is a crossing when 20P = wH or 20Q = wH. Each comparison admits any shared integer j with both times in [(2j−1)/(2·10ⁿ),(2j+1)/(2·10ⁿ)]. This describes independent nearest rounding, including ties, at n decimal places. The time labels refer to clearance, with no change of time scale or unknown offset.

## Seven and below

The two examples are regular and have opposite conic types. They have the same rounded endpoint positions and cross every threshold exactly once. Strict signs on both sides of each seven-place time cell put the two crossing times inside that cell. Each of those fifteen particular cells lies within one shared cell at each coarser precision. That last check matters. Decimal cells for successive resolutions need not be nested in general.

## Eight and above

Use X1, X5, X8, X11 and all four y changes. The clock prints the following times at eight places.

| Event | Time | Threshold in translated coordinates |
|---|---:|---:|
| X1 | 0.01054187 | 1/20 |
| X5 | 0.37284583 | 9/20 |
| X8 | 0.64436897 | 15/20 |
| X11 | 0.91571673 | 21/20 |
| Y1 | 0.15635038 | 9/20 |
| Y2 | 0.37763959 | 11/20 |
| Y3 | 0.59891637 | 13/20 |
| Y4 | 0.82018068 | 15/20 |

The proof encloses each reference crossing strictly inside its cell. For nine or more places two readings in one cell differ by at most 10⁻⁹. Each of the [eight widened intervals](examples/windows.json) contains both the entire eight-place cell and this fine-clock neighborhood. The integer endpoints `before` and `after` have denominator 2,000,000,000.

At a left endpoint the relevant polynomial 20P−wH or 20Q−wH must be nonpositive. At a right endpoint it must be nonnegative. These are linear inequalities in nine coefficients. Define W = 100000Q−40903P−36372H. Linear elimination with H(0)>0 proves

~~~text
W(0) < 0       W(1/2) > 0       W(1) < 0       H(2000) < 0.
~~~

The last test evaluates the polynomial algebraically far outside the sweep. There is no measurement out there. The positive value at zero and negative value at 2000 imply a positive discriminant for H. The number 2000 is a convenient test argument, with no claim of optimality.

The first three signs say the image lies below, above, then below one fixed slanted line. A straight trajectory with increasing x cannot do that. The formal determinant identity multiplies the signed coordinate increments by these three heights. All three terms have the same strict sign. So the three coefficient rows form an invertible matrix M.

## Turning these facts into geometry

In homogeneous coordinates the motion is M(1,t,t²). Apply the adjugate matrix to a point (x,y,z), obtaining (a,b,c). The equation 2(b²−ac)=0 contains the trajectory. Its symmetric matrix has determinant −2 det(M)⁴, so the conic is nondegenerate. For its two-by-two quadratic block, the squared off-diagonal entry minus the product of the diagonal entries is

~~~text
det(M)² · (H₁² − 4H₀H₂).
~~~

The sign is positive for a proper hyperbola. The rival below the threshold has strictly negative sign and real points, giving a proper ellipse.

## Independent calculations

The two proof assistants derive the four inequalities directly. [Python](data.py) independently solves four transposed linear systems over exact fractions. Positive weights on eight valid inequalities give each claimed bound after adding a strictly negative multiple of H(0). The [log](results/Agreement.txt) shows these multiples. Rust finds the events by bisection on the original pivot-arm geometry and the rival polynomials. Both builds match the separate quadratic-root calculation for 0 through 9 time places.

The discrete calculations do not provide the general theorem. [ClockFaces.minimal_law](lean/ClockFaces.lean) and its [Rocq counterpart](rocq/ClockFaces.v) quantify over all nonnegative clock precisions and all eligible competitors.
