# Why five corners are enough

[Try it](index.html) · [Result](README.md) · [Proof map](MAP.md) · [Contact data](examples/five.json)

## The geometry being priced

Use the same [62 rounded vacancy centers](examples/70-32.csv) as in the earlier sunflower experiment. Count rows starting at zero after the header. A grid unit is 0.001 of the disk radius. A vacancy is a closed unit square about its center. Requiring one contact at least c from every original edge amounts to intersecting the concentric closed square of side w = 1 − 2c.

The largest possible common margin on seven vacancies was proved in [Room to spare](lean/pinned/Clearance.lean). It is c = 497/2792, so w = 899/1396. Contacts at new inner corners are strictly inside the original squares. Allow any two nonzero finite straight segments with a freely placed shared endpoint C, counting each distinct vacancy once. The minimizing joint falls outside the overlap lens. Requiring it inside would be a different problem.

Take vectors from C toward the tips. Let P be their dot product and D their signed determinant. We prove P > 0. The angle between the arms is acute and has tangent |D|/P. If one walks in on one arm and out on the other, the turn is the supplement of that opening. We maximize the opening tangent to minimize the travel turn. Angles here are in degrees.

## What must go on which arm?

Any seven hits require at least four on one supporting line. A [checked certificate](lean/pinned/BentTrial.lean) on the larger unit boxes shows that a line meeting four can meet only rows 11, 2, 22, 57. Shrinking keeps that restriction. The assignment proof carries the original inset contacts to the corresponding arms, including when we exchange the arms. The remaining arm must reach three other vacancies.

The [three-corner result](lean/pinned/ThreeCorners.lean) applied to rows 11, 22 and 57 forces the first supporting line and three signs of displacement at this width. Here a plus sign denotes +w/2 along the indicated axis and y increases downward on the screen.

| Gap | Center | Forced offset at the optimum |
| --- | --- | --- |
| 11 | (−510, 228) | (+,+) |
| 22 | (131, 80) | (−,−) |
| 57 | (623, −35) | (+,+) |
| 56 | (239, −758) | (+,−) |
| 61 | (635, −320) | (−,+) |

The first three rows already give **263x + 1133y = 249287/2**. Row 2 has room. It is the last two rows in the table that we still have to earn.

## Why a different trio cannot beat this one

Relax all inset contacts to their original unit squares. The [earlier direction sweep](lean/pinned/GentleTurn.lean) uses the common endpoint and the fact that the first arm stays on one side of the second arm’s supporting line. It forces both vectors to have the same nonzero horizontal sign. Reverse both vectors together if necessary. With first vector (x,y) and second (z,h), take x,z positive. The earlier bounds give −3 ≤ h/z ≤ 439/395. This relaxation supplies bounds on the actual directions. It never moves the joint.

Write s = 263/1133. The first slope is −s. For m = h/z in the above range, 1 − sm > 0. The opening tangent is |m+s|/(1−sm). The signed ratio increases strictly with m because its derivative is (1+s²)/(1−sm)². The entire negative branch of the signed ratio is dominated by the value at m = −3 in absolute value. That gives 3136/1922, strictly smaller than 419471661/232137350. The paired integer proof checks the inequalities without using derivatives.

To equal or improve the proposed answer a second slope must therefore satisfy

~~~text
612347/551917 ≤ m ≤ 439/395.
~~~

Invert that positive interval. It fits strictly inside [8997/10000, 9014/10000). A necessary condition for unit boxes p and r to admit the same line for t = 1/m in this interval is

~~~text
(px − rx − 1) + t (ry − py − 1) ≤ 0
~~~

and also the comparison with p and r exchanged. This comes from the projection x − t y. A linear expression that can be nonpositive somewhere in the half-open interval must be nonpositive at the left end or strictly negative at the right end. The pair test allows each comparison its own value of t. This can keep spurious pairs, so exclusion remains sound.

Join every pair that survives both comparisons. Lean and Rocq check that deleting 56 leaves no triangle, deleting 54 leaves no triangle and deleting 61 leaves no triangle. Any actual trio must form a triangle. Thus all three rows are compulsory in the competitive range. The [independent reader](crosscheck.py) also checked all 30,856 trios of the 58 remaining rows.

## Squeezing the second arm

Rows 56 and 61 are separated by 396 units horizontally and 438 vertically. The horizontal run between their contacts is at least 396 − w, and the rise is at most 438 + w. Therefore

~~~text
m ≤ (438 + w)/(396 − w) = 612347/551917.
~~~

Equality needs both extremes at once. This forces the signed offsets in the last two rows of the table. The second line must be **612347x − 551917y = 565078902**. Substituting the two slopes gives

~~~text
232137350 |D| ≤ 419471661 P,   P > 0.
~~~

At equality the unique intersection of the two supporting lines is

~~~text
C = (202579217873, −20654479409) / 239698092.
~~~

The seam can be traversed in either direction. Its tips may extend along the same rays. The equalities determine the joint and the two lines, leaving that freedom intact.

## A connected path attains equality

The [integer certificate](examples/five.json) supplies the joint, both tips and seven contact points with common denominator 23255988282024. Numerators are decimal strings to avoid rounding large integers in JavaScript. Each proof checks the contact bounds, line equations and segment ranges. The first arm goes through rows 11, 2, 22 and 57. The second goes through 56, 54 and 61. Rows 2 and 54 retain slack. The binary-integer certificate is lifted back to the identical natural-denominator Track definition to avoid constructing huge unary naturals in Rocq.

The old full-margin example has tangent 69881/38705. The strict comparison is

~~~text
69881/38705 < 419471661/232137350 < 339815/187389.
~~~

The last value belongs to the zero-clearance optimum. We convert each tangent to an angle before taking the differences.

## Between the endpoints

Here is a separate hand argument for the slider. It uses the same forced quartet and the same conservative trio screen. The new paired optimum above is for full clearance.

Let 899/1396 ≤ w ≤ 1. The most negative possible first slope in coordinates with positive horizontal direction has magnitude s(w) = (148+w)/(641−w), by comparing rows 11 and 22. The earlier slope interval also gives s ≥ 1/5. The second slope ceiling is m(w) = (438+w)/(396−w). Any slope at or above this ceiling passes through the same narrow interval test since m(w) ≥ m(899/1396). The mandatory pair 56 and 61 thus proves the ceiling. On the positive branch the opening increases with each of m and s. The negative branch is bounded by (3−1/5)/(1+3/5) = 7/4, strictly smaller than the full-margin opening tangent.

To reach both slope bounds, put each line through the midpoint of its limiting pair. The midpoints stay at (−189.5,154) and (437,−539). Use normals (148+w,641−w) and (438+w,−396+w). Their sums of absolute components are constant, 789 and 834. For each required center, the signed distance in the maximum-coordinate norm is therefore affine in w. Being within ±w/2 follows throughout the interval from the verified contacts at both endpoints. The strict endpoint inequalities for the other rows explain why row 57 joins the four corner contacts only at the last step.

The lines meet to the right of x = 700. At x = 700 the first has y greater than −60 because s ≤ 149/640, and the second has y less than −240 because m ≤ 439/395. One line is descending and the other rising. All target boxes lie to the left of 700, so the two finite arms can extend leftward from that joint to cover them. Thus the path works over the entire interval. Its opening tangent simplifies to

~~~text
(339366 + 451w − 2w²) / (189012 − 1623w).
~~~

The reader separately checks 1,001 exact positions along this path. The **Fixed clearance** control follows a different path. It interpolates the second line from the earlier full-margin example to the optimum. Both outer blue contacts fail together when extrapolated beyond the optimum.

## Proof boundary

The Lean and Rocq statements quantify over arbitrary common positive integer scales with integer coordinates and compare products exactly. The real-coordinate interpretation follows the same inequalities. For the inherited count certificate alone one can replace a real line meeting rational boxes by a rational line preserving the hits. Normalize the sum of the absolute normal components to one and fix their signs. The projected intervals have a common point exactly when all pairwise lower-to-upper inequalities hold, a finite system of rational linear inequalities in one parameter. A nonempty interval has a rational choice and a rational level. The angle argument uses the actual directions, the same-side tests and the displayed inequalities directly. There is no rounding of contenders to a sampled list. No claim about a biological mechanism follows from this fixed simulation.

## Unresolved

[Two bends](NEXT.md) would change the counting step.
