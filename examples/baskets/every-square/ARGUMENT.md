# Every square the moving joint could print

[Explore](index.html) · [Result and replay](README.md) · [Proof map](MAP.md)

## Why one rival is enough

Suppose an observer sees a coordinate pair rounded to the nearest tenth, millionth or any intermediate decimal unit. The observation is a square around the printed pair. A curve survives if it meets every such square. To show that six places cannot force a hyperbola **for any schedule**, it is enough to find one real ellipse that reaches every possible square on that grid. We will do it with the same ellipse on all seven grids, including integer rounding.

## The arc

Write r for a fraction of the maximum clearance, 0 ≤ r ≤ 1. In the original spatial units set w = 1 − 497r/1396 and use the two pivot arms

~~~text
X = 641 − w       Y = 148 + w       Z = 396 − w       H = 438 + w
L = 308X − 379Y   J = 874H + 1078Z  N = XH + YZ
(x,y) = ((ZL + XJ)/(2N), (HL − YJ)/(2N)).
~~~

Both systems check the expansion after clearing 1396², positivity of the denominator and the following bounds throughout the arc.

~~~text
844 ≤ x ≤ 846
−86.620651 ≤ y ≤ −86.168726
~~~

The quadratic for the parent and the rival take the form

~~~text
f(x,y) = ax² + bxy + cy² + dx + ey + g.
~~~

| Term | Parent | Rival |
| --- | ---: | ---: |
| x² | 290 | −284039262010000 |
| xy | −1623 | −1070470000000000 |
| y² | −245 | −25440000000000000 |
| x | −198825 | 5562384214312451800 |
| y | 274110 | −16143578182700000000 |
| 1 | −131857839 | −5778266635398730000881 |

The parent vanishes along the arc. The discriminants have opposite signs. Both homogeneous determinants are nonzero. The rival has real points, established below by the existence of intersections. These facts make it a proper ellipse.

One way to recover the rival is to take U = (1000000(y+86.3949) − 409034(x−844.59))/120 and V = 2(x−844.59). If the parent polynomial is P, use 1000000P − 27U² − 5UV − 11U − V − 2/5, then clear the common factor. The search favored a small change on the arc and agreement of signs at close grid vertices. The proof uses the displayed integer coefficients.

## The integer argument

At precision n let k=10ⁿ. A rounding square is centered at (i/k,j/k) with half-width 1/(2k). Its vertices are of the form ((2u+1)/(2k),(2v+1)/(2k)). Test their signs with the homogeneous polynomial

~~~text
F(X,Y,Z) = aX² + bXY + cY² + dXZ + eYZ + gZ²
~~~

Multiplication by Z² preserves the sign for positive Z. The generous rectangle [838,852] × [−89,−84] contains every corner used in this argument. The parent increases in x and decreases in y throughout this rectangle.

Fix a grid and an integer horizontal row v. It would be expensive to check every x vertex in that row. Instead choose integers a₀, m, b₀ with m>0 and partition the integer columns by

~~~text
m u ≤ a₀ v + b₀        or        m u ≥ a₀ v + b₀ + 1.
~~~

There is no integer case between these two inequalities. In the homogeneous coordinates at scale 2km the two separating lines have inputs

~~~text
X = 2(a₀v+b₀)+m     or     X+2
Y = m(2v+1)                Z = 2km.
~~~

A receipt certifies an interval of rows on which both polynomials are strictly negative on the first line and strictly positive on the second. Both increase with x on the enclosing rectangle. Every vertex therefore has the same strict sign for both conics.

For a quadratic on a segment with endpoints A,B write its mixed coefficient as M(A,B) = F(A+B) − F(A) − F(B). Then

~~~text
F(sA+tB) = s² F(A) + st M(A,B) + t² F(B).
~~~

Check the common strict sign at both endpoints and on the mixed coefficient. Take the nonnegative integer weights h−v and v−l on the interval [l,h]. Since l<h, at least one weight is positive. This checks every intermediate row with no assumption about the smoothness of a rounded label.

The binary tree joins adjacent integer intervals [l,j] and [j+1,h]. The roots cover all needed rows. There is no need to sample time. The following table counts rows of grid **vertices** in the enclosure. It does not count observations or cells.

| Places | Rows checked | Intervals |
| ---: | ---: | ---: |
| 0 | 4 | 1 |
| 1 | 7 | 1 |
| 2 | 48 | 2 |
| 3 | 455 | 7 |
| 4 | 4,523 | 32 |
| 5 | 45,195 | 149 |
| 6 | 451,928 | 718 |
| **Total** | **502,160** | **910** |

[Every interval](examples/strips.csv) · [Lean proof of the covering argument](lean/Vertex.lean) · [Rocq proof](rocq/Vertex.v).

## From vertices to every possible time

A true point in the square puts the parent at or below zero at the corner with the smaller x and larger y. At the opposite corner the parent is at or above zero. The vertex result rules out equality, so the two signs are strict and opposite for both polynomials. The intermediate value theorem applied along the diagonal now gives a point of the ellipse **strictly inside** the square. This even covers a true point on a rounding boundary, whichever valid report is kept.

The same argument applies point by point to an arbitrary schedule. It allows different precisions on different reports as long as both coordinates within each report use one precision and each hidden point is free.

## Closing the minimum

At seven places the five chosen times put the true points near alternating corners. The maximum of one normalized conic coefficient occurs at a single specified corner of the ten-coordinate box. Its strict negative sign and the positive sign in the chord direction force a positive discriminant. A nonzero minor gives uniqueness and another determinant certifies a proper conic. The proof bounds the full interior by exact finite differences. [Lean](inherited/BandCases.lean) · [Rocq](inherited/BandCases.v).

**SevenExactly.minimum_law** brings those results into the same observation model. It evaluates all five prescribed fractions directly on the real trajectory and checks that the intended pairs really are nearest reports. Spatial coordinates in the last step are uniformly scaled by 2k to make each box have radius one. Linear and constant coefficients of the rival are scaled with the appropriate powers. This preserves type.

The lower result already applies to the weaker demand that every nonzero compatible polynomial be a proper hyperbola. The upper result also certifies existence and a nonzero minor for each independent choice. No lower bound relies on failure of a particular algorithm for detecting hyperbolas.

## Controls

The [direct Python audit](data.py) solves for each row crossing by integer square root and rechecks both signs. The [Rust reader](reader/rows.rs) independently bisects both polynomials. Their row decisions agree in two Rust builds. Subtracting 3,000,000 from the rival constant produces a mismatch at row −86,206,444 at six places.

The lab magnifies a corner of the square whose center prints as (845.050923, −86.206443). Its sample occurs at r = 0.916551760364558242. The interactive nudge subtracts 10,000,000 to make the separation easier to see. It changes the rival alone. The drawing is approximate, and the original result comes from the exact argument above.
