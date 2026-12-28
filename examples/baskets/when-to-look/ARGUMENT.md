# What the timing buys

[Schedules](index.html) · [Result](README.md) · [Theorem inventory](MAP.md)

## What changes and what stays fixed

The five positions are sampled from the same optimal joint motion as in The twelfth place. In that study, readings at 0%, 25%, 50%, 75% and 100% of maximum clearance needed twelve digits after the decimal point. Here we choose times in advance from the original thousand-step control. We still round x and y independently to their nearest decimal centers. Each point may then move anywhere in its closed square, including its boundary. There are ten independent unknown coordinates.

The designer knows the path and the decimal grid. The reader tests every conic compatible with the rounded points. If the reader could assume the original hyperbola equation, no measurement would be needed to identify the type. We ask what the readings alone force.

## Five exact measurements

Let i be a tick from 0 to 1000. Let r = i/1000 be the fraction of maximum clearance, c = (497/2792)r and w = 1 − 2c. In particular 44.4% is an exact fraction of the **clearance range**. Nothing in the result assumes uniform speed along the spatial arc.

The two lines pivot through (−189.5,154) and (437,−539). Their intersection at width w has the following coordinates.

~~~text
X = 641 − w       Y = 148 + w       Z = 396 − w      H = 438 + w
L = 308X − 379Y   B = 874H + 1078Z   N = XH + YZ
(x,y) = ((ZL + XB)/(2N), (HL − YB)/(2N)).
~~~

In [TimedReports](lean/TimedReports.lean) the input denominator is 1,396,000 and the retained width numerator is 1,396,000 − 497i. The proof computes the exact centers by integer inequalities. It checks all five reports for (0,125,444,828,1000) strictly within half a final decimal place. In [Timing](lean/Timing.lean) the theorem eleven_boxes_law shows that compatibility with these rounded observations is equivalent to membership in the five boxes used in the geometric proof. The strict inequality for the source gives a unique nearest integer. Candidate points may still sit on an edge.

## How the schedule was found

The goal is to put a safety margin around the inferred conic type. It matters which way the center of a rounding square moves relative to the true point. An observation that falls close to an edge can place most of its uncertainty on a useful side. That can help a reader who receives a fixed report and hurt an observer with an imperfect clock.

The [reproducible search](data.py) computes signed remainders of both exact coordinates in units of the last decimal place. As a heuristic it projects them onto the integer direction (29,−71), approximately perpendicular to the chord. It ranks ticks near 15%, 50% and 85%, each in a window of ±80 ticks. The preference alternates low, high, low. Here are the four retained candidates from each window, in order.

| Window | Candidate ticks |
| --- | --- |
| First interior | 125, 75, 165, 162 |
| Middle | 444, 537, 495, 421 |
| Last interior | 828, 812, 853, 826 |

The interval test succeeds for nine of the 64 combinations. The first is (125,444,828). The ranking is a discovery aid. Its coefficients never enter the mathematical guarantee.

## Why corner sampling alone cannot prove the answer

With four corners per square, the finite test has 4⁵ = 1,024 cases. The fitted quadratic changes nonlinearly with the measurement errors. A claim about all placements needs a bound between those cases. We use interval arithmetic for that step.

Write [A,B,C] for the signed double area of the corresponding triangle. Let Tᵢⱼₖ = −[i,j,k] with points numbered in order P,Q,R,S,T. All the triangle factors used below are strictly positive throughout their boxes. Set

~~~text
u = T₀₂₄ T₁₂₃
v = T₀₁₂ T₂₃₄
F(z) = u [P,Q,z][T,S,z] + v [P,T,z][Q,S,z].
~~~

Each product of lines vanishes on four of the five points. The two terms cancel at the fifth. This gives an explicit conic through the chosen points. Translate P to the origin and write the polynomial as Ax² + Bxy + Cy² + Dx + Ey.

## The two directions

For i < j let dxᵢⱼ and dyᵢⱼ be the coordinate differences, and put kᵢⱼ = dxᵢⱼ − 2dyᵢⱼ. The quadratic part Q₂ has evaluations

~~~text
Q₂(1,0) = A = v dy₀₄ dy₁₃ − u dy₀₁ dy₃₄
Q₂(2,1) = 4A+2B+C = v k₀₄ k₁₃ − u k₀₁ k₃₄.
~~~

The second test uses slope 1/2. The previous study’s diagonal test gives bounds too loose here.

For eleven places work in units of half a last decimal place. A center becomes an integer pair doubled and every uncertainty interval has radius one. Each dx or dy ranges at most two units from its center and each k at most six. For a triangle, bound the two products in

~~~text
Tᵢⱼₖ = dxⱼₖ dyᵢⱼ − dxᵢⱼ dyⱼₖ.
~~~

At each subtraction the lower bound uses the first lower endpoint minus the second upper endpoint. At each multiplication we check nonnegativity before combining lower endpoints and upper endpoints. Dependencies between these factors may make the intervals wider than necessary. Nevertheless the resulting [exact bounds](results/Agreement.txt) give A < 0 and 4A+2B+C > 0 everywhere. The discriminant satisfies

~~~text
B² − 4AC = (B + 4A)² − 4A(4A + 2B + C) > 0.
~~~

The conic is proper because the determinant expression

~~~text
AE² − BDE + CD² = u v T₀₁₄ T₀₁₃ T₀₃₄ T₁₃₄ (u + v)
~~~

is strictly positive. A pair of lines would have zero determinant. The four-by-four minor on the columns xy, y², x, y of the translated rows Q,R,S,T equals A and is nonzero. The paired proofs also derive proportionality directly. Subtract suitable multiples of any two fits to cancel their x² terms. The resulting polynomial has all coefficients zero by this minor. Thus the fitted conic is unique up to scaling.

## Ten places fail and higher precisions succeed

Here are two possible reconstructions. At ten places both agree with the report. The same two remain compatible at every lower decimal precision. Every contact is strict.

| Reading | x for both | Hyperbola y | Ellipse y |
| --- | ---: | ---: | ---: |
| P | 844.038366464105 | −86.620650942425 | −86.620650942425 |
| Q | 844.176329710716 | −86.564166697605 | −86.564166697605 |
| R | 844.528597944774 | −86.420010813616 | −86.420010813617 |
| S | 844.952999857086 | −86.246465970735 | −86.246465970735 |
| T | 845.143222387436 | −86.168726820737 | −86.168726820737 |

The proofs check both fits, rank, determinant and discriminant. They differ by one trillionth of a grid unit in R’s y-coordinate. This lower bound uses this particular schedule.

For twelve and all later places the proof uses an independent second envelope. Scale the inputs by 10¹² and allow a full unit of displacement from the twelve-place centers. The same interval inequalities remain strict. The exact original point is less than 1/2 unit from the twelve-place center. For gain g ≥ 2, further rounding can add at most 1/(2g), and another 1/(2g) covers the whole new box. For g = 1 the unique twelve-place report itself suffices. This argument avoids assuming that successively rounded boxes nest.

## The price of being early

Moving the third reading to tick 445 restores both conic types at eleven places. The exact centers give a hyperbola. Starting at the centers, move each x-coordinate by alternately +0.45, −0.45, +0.45, −0.45, +0.45 of a final decimal unit, with opposite shifts on y. The result is strictly inside the same boxes and gives an ellipse. See one_step_law in [TimedReports](rocq/TimedReports.v).

An even smaller change is illuminating. Move only the third time from 0.444 to 0.44399999999999. One final y digit changes.

| Third time | Third y report | Hyperbola corners | Ellipse corners |
| --- | ---: | ---: | ---: |
| 0.444 | −86.42001081360 | 1,024 | 0 |
| 0.44399999999999 | −86.42001081361 | 1,009 | 15 |
| 0.445 | −86.41955889595 | 1,020 | 4 |

The [separate proof](examples/Early.lean) checks a hyperbola at the new centers and an ellipse with signed displacements of 0.4 final units. The altered third observation is earlier by 10⁻¹⁴ of the full normalized clearance range. This shows why the timing assumption matters. It does not establish the smallest harmful change.

## What the scan establishes

Holding ticks 0, 125, 828 and 1000 fixed leaves 702 distinct middle ticks. For 653, at least one corner gives an ellipse. For 45 others all corners pass but this interval bound is inconclusive. Four pass the exact interval calculation, namely 421, 444, 495 and 537. The paired universal proof was run for 444. The other passes are recorded as executable interval tests.

## Unresolved

[Timing tolerance and other schedules](NEXT.md) remain open.
