# Six values leave an escape

[Lab](index.html) · [Evidence](MAP.md) · [What is measured](README.md)

## The rule

Use increasing (P/H,Q/H) with P,Q,H quadratic or lower and H positive on the unit interval. The parent is the bend in the original sunflower experiment, in coordinates shifted by (−844,+87). The independent variable is the fraction of maximum clearance. A printed clock digit uses nearest rounding, with both adjacent reports admitted at a tie. All reported comparisons are separate.

There are eleven x changes and four y changes when coordinates are printed to tenths. A design chooses in advance which of those fifteen thresholds to record. It wins when every allowed competitor matching the selected times has a nondegenerate hyperbolic image. No inference is licensed from a missing event, an endpoint or the absence of additional events.

## Two measurements on one side

With just two x times, keep the true y motion and use x = ay+b. Both coordinates of the reference increase, so the two equations admit a positive slope. With one or zero times the construction is easier. Adjusting the other axis gives the symmetric case. Thus any budget of six or less leaves a straight path unless the split is three plus three.

## Three and three, anywhere

Even if we know the exact times and exact values, fit one ordinary quadratic per coordinate. For one triple a<b<c, define

~~~text
U = (f(b) − f(a)) / (b − a)
V = (f(c) − f(b)) / (c − b)
K = (V − U) / (c − a)

g(t) = f(a) + (t − a)(U + K(t − b)).
~~~

Each quadratic hits its assigned measurements. It could have turned around between observations, or the pair might have collapsed into a line. The proof addresses both possibilities for the specific parent.

| Parent coordinate | Range of U | Range of K |
|---|---|---|
| x | (1, 1.2) | (0.001, 0.01) |
| y | (0.4, 0.5) | (−0.01, 0.0001) |

The divided differences are estimated by cancellation in the known rational functions before taking bounds. No lower bound on the spacing is required. For both fitted quadratics the linear coefficient lies strictly between 0.2 and 1.4, and the absolute quadratic coefficient is below 0.01. Each fit increases on the entire interval. If the two fits have coefficients (a₀,a₁,a₂) and (b₀,b₁,b₂), then a₁b₂−a₂b₁ is strictly negative by the table. With the constant denominator 1, this gives a proper parabola. Matching the exact observations also matches any rounded comparison.

## One successful seven

Keep X1, X5, X11 and Y1 through Y4. These are ordinal changes on each axis. Amounts are in original grid units.

| Axis | Thresholds | Crossing times rounded to eight places |
|---|---|---|
| x | 844.05, 844.45, 845.05 | 0.01054187, 0.37284583, 0.91571673 |
| y | −86.55, −86.45, −86.35, −86.25 | 0.15635038, 0.37763959, 0.59891637, 0.82018068 |

The [eight-place windows](examples/seven.json) use the same envelopes as the earlier experiment, widening where needed to include every finer print. In each row the last two integers are the lower and upper bounds with denominator 2,000,000,000.

**Four y changes control H.** Take endpoints of the four windows in the order left, right, left, right. At each endpoint sᵢ the signed inequality compares Q(sᵢ) with yᵢ H(sᵢ). The third divided difference of Q is zero. The coefficients on Q alternate, so elimination yields

~~~text
A H₀ + B H₁ + C H₂ ≤ 0,   C > 0,   AC > B².
~~~

The integer coefficients are in [FourY](lean/FourY.lean), independently recomputed in [data.py](data.py). Multiplying the discriminant H₁²−4H₀H₂ by C² gives a lower bound of (CH₁+2BH₀)²+4(AC−B²)H₀². Hence it is strictly positive.

**Three x changes exclude the line.** Evaluate W = 100000Q−40903P−36372H at the right endpoint of the first x window, the left endpoint of the fifth and the right endpoint of the last. The y inequalities and positivity of the denominator at both ends of the sweep bound Q/H there. At these times the x constraints force W to have signs −,+,−. The path crosses the same slanted line twice while x increases. The signed area identity in FourY therefore makes the coefficient matrix invertible.

The earlier [image identities](lean/ImageForm.lean) now give a proper hyperbola and [the earlier rival](lean/ClockFaces.lean) bars every clock precision below eight.

## Why the two questions differ

The matched endpoint here is about the conic type. The earlier exact-recovery argument needs eight scalar equalities to determine the entire motion. Its perturbation can be made arbitrarily small because the constraints on coefficient increments are homogeneous. The reference denominator and both derivatives are bounded strictly above zero on the compact sweep. Small enough perturbations preserve these conditions, so monotonicity does not identify the motion from seven equalities either. This continuity explanation connects the studies. The formal minimum here concerns the shape alone.
