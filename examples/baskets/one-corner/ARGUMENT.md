# Why one corner controls the whole box

[Schedules](README.md) · [Change a point](index.html) · [Formal route](MAP.md)

## The clocks

Keep the original coordinate axes, one unit equal to 0.001 of a simulated disk radius. For a tick i on the 10¹³-step clock, r = i/10¹³ is the fraction of maximum clearance. The two pivot lines give the point

~~~text
w = 1 − 497r/1396
X = 641 − w       Y = 148 + w       Z = 396 − w       H = 438 + w
L = 308X − 379Y   J = 874H + 1078Z  N = XH + YZ
(x,y) = ((ZL + XJ)/(2N), (HL − YJ)/(2N)).
~~~

Each coordinate is independently rounded to the nearest decimal center. The proofs check the strict calibration inequalities at the chosen precision. Readers may use every real point in the five closed squares. This includes all edge and corner coincidences.

## Finding useful times

The [search](data.py) starts near 0, 0.146447, 0.5, 0.853553 and 1. Near each start, it scans vertical rounding edges. It favors positions close to the upper-right corner for the first, third and fifth point and close to the opposite corner for the rest. The score uses the projection (29,−71), approximately normal to the chord. The windows contain 30,000, 1,500 or 150 vertical steps on either side, according to the target digit.

After finding a favorable report, the search brackets the time interval with the same printed pair on a grid of 10⁻¹⁸ of the sweep. It then looks for a simpler time near the middle. Both kernels check the reported results directly. The ranking strategy plays no role in the guarantee. Choosing times this carefully uses information about the model and its printing rule. It does not claim an improvement at arbitrary or unknown times.

## A direction of each sign

Label the five selected points P,Q,R,S,T, in that order, with indices 0 through 4. Write [P,Q,Z] for signed double area and Tᵢⱼₖ = −[i,j,k]. Each of the eight area factors used in the proof stays strictly positive. Set u = T₀₂₄T₁₂₃ and v = T₀₁₂T₂₃₄. The inherited line-product polynomial

~~~text
F(Z) = u [P,Q,Z][T,S,Z] + v [P,T,Z][Q,S,Z]
~~~

vanishes on all five points. Its quadratic part is Q₂(x,y) = Ax² + Bxy + Cy². The outer chord direction (a,b) = T−P has a useful property. The second product of lines drops out and

~~~text
Q₂(a,b) = u T₀₁₄ T₀₃₄ > 0.
~~~

So it suffices to make the horizontal value A negative. The reason is

~~~text
(B²−4AC)b² = (2Aa+Bb)² − 4A Q₂(a,b) > 0.
~~~

In coordinates translated to P, a four-column minor on xy, y², x and y is A. Hence the fit is unique up to scale. A nonzero multiple of the homogeneous determinant equals u v T₀₁₄ T₀₁₃ T₀₃₄ T₁₃₄ (u+v), which is positive. This also rules out a pair of lines.

## A finite move, with the other four points free

Hold four points p,q,r,s in order and vary a fifth from w to z within one square. Write dx(p,q)=x(q)−x(p), and likewise dy. Put

~~~text
f = T(p,q,r) dy(q,s)
g = T(q,r,s) dy(p,q)
U = f dy(r,s) dy(p,z) − g dy(p,r) dy(s,z)
V = f dx(r,s) dy(p,z) − g dx(p,r) dy(s,z)
    − f T(r,s,w) + g T(p,r,w).
~~~

For the coefficient A of the five-point tuple (p,q,r,s,·), expansion gives the **exact** finite difference

~~~text
A(z) − A(w) = dx(w,z) U − dy(w,z) V.
~~~

The signed interval checks verify U > 0 and V > 0 over the entire boxes, allowing both w and z to vary. Each multiplication uses all four endpoint products, so this remains valid across zero. It follows that the fifth entry maximizes A at the largest x and smallest y.

Moving a point from its original slot to the last slot reverses the determinant sign once per exchange. Thus the first, third and fifth slots favor (+,−). The second and fourth favor (−,+). Move each point to that corner in turn. Every move is valid for **any** choices of the four other points. This proves the bound throughout the ten-dimensional box.

## The label 409

The ten coordinate signs in order x₀,y₀,…,x₄,y₄ are +−, −+, +−, −+, +−. Encode an upper endpoint by 1 and a lower by 0, starting with x₀ at the least significant bit. The set bits are 0, 3, 4, 7 and 8. Their weights sum to **409**.

The [independent check](results/Agreement.txt) finds that this vertex alone maximizes A among the 1,024 vertices and verifies all 5,120 one-bit moves toward it for each target. The interval proof is stronger than the vertex sweep. It checks every intervening real placement. This criterion is sufficient when the sign tests pass. No inference follows merely because one of those tests fails.

## What happens at other precisions?

At the target digit, double the integer centers and take unit radii. The maximal A remains negative. At twelve places keep the integer centers undoubled and enlarge each radius to one whole grid step. The same argument works on that larger box. For every finer report, the true coordinate is within half a step of the twelve-place center. The reported center and the unknown point can move by at most another tenth of the twelve-place step in total. Thus every such report is covered.

For all remaining precisions a single pair of witness sets works per clock. Write each eleven-place center in trillionths. This is one hyperbola. Add (+3,−3), (−3,+3), (+3,−3), (−3,+3), (+3,−3) in order. This gives a proper ellipse. Both proof systems check the signs, incidence, nonzero determinants and strict report membership at each claimed precision individually.

The time choices put the true points very near alternating corners. Most of the allowed motion goes toward making A more negative. Printing the same exact points afresh at the next precision gives smaller boxes, but these can reach past the old edges. Retaining a successful old report while adding a new one cannot introduce any rival.
