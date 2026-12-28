# Crossing together

[Watch the two dots](index.html) · [Result](README.md) · [Proof route](MAP.md)

## The question behind the clock

The previous study supplied one point on a rival ellipse for each position on the original hyperbola. Taking a diagonal through every cell gives one such point. Repeating that choice independently can leave the rival motion still for a while and then make it jump.

This study moves the choice outside the time quantifier. We construct one pair of continuous real functions f and g. For **every** clearance fraction t from zero to one, (f(t),g(t)) lies on the fixed ellipse and gives the same coordinate reports as the real bend. Both functions are strictly increasing on this interval.

## What the geometry supplies

The original sweep has positive denominator and strictly increasing coordinates. Its coordinates are P(t)/D(t) and Q(t)/D(t), with P,Q,D the quadratics in [SamePoint](lean/SamePoint.lean). For a < b, the numerator of the horizontal difference factors as (b−a) times a positive expression. The same holds vertically. Both factorizations are checked.

The ellipse supplied by the preceding study has equation

~~~text
F(x,y) = Ax² + Bxy + Cy² + Dx + Ey + G = 0.
~~~

On the enclosing rectangle [838,852] × [−89,−84] its polynomial increases strictly to the right and decreases strictly with positive y. Consequently x₁ < x₂ exactly when y₁ < y₂ for points on the same branch in this rectangle. At a fixed x there is at most one such y. Between two known points the intermediate value theorem supplies it.

The vertical derivative is negative. This selects the negative square-root branch of the quadratic formula. A global continuous extension is

~~~text
h(x) = [−(Bx+E) − √|(Bx+E)² − 4C(Ax²+Dx+G)|] / (2C).
~~~

The absolute value is harmless at points of the branch. There the radicand is the square of the vertical derivative. Only the bounded part of the graph between the selected endpoints is used.

## Joining two visits

A grid line, or wall, is any horizontal or vertical line at j/2,000,000 for an integer j. All nearest decimal boundaries through six places are walls, and many walls are extra.

Start at two times a < b with matching ellipse points in increasing order. If a wall lies strictly between the two parent x coordinates or between the two y coordinates, continuity gives a time c strictly between a and b when the parent reaches that wall. The shared-point theorem provides a matching ellipse point at c. Exact equality at the wall puts the new point strictly between the original two in that coordinate. Monotonicity on the ellipse puts both coordinates in order.

Split at c and repeat. To prove termination, enclose both coordinate ranges in intervals with integer wall indices. A split replaces one lower or upper index by a strictly intermediate index. The sum of the two index spans decreases on both children. The integer bound 6,000,001 used to start this induction is a convenient overestimate. The crossing count is proved separately.

When neither coordinate has a wall strictly between its endpoints, connect the ellipse endpoints by letting f vary linearly with time and taking g = h ∘ f. At every interior time, the coordinates remain strictly between their endpoints. Thus all comparisons with walls agree. At either endpoint they agree by the chosen matches.

To join the horizontal functions on the two subintervals, write

~~~text
joined(t) = left(min(t,c)) + right(max(t,c)) − left(c).
~~~

The values at c are equal. The joined function is continuous, equals the required piece on either side, and increases strictly through the seam. Composing with h gives the vertical coordinate. This construction allows the speed to change at the joins.

## What counts as an event

In lattice units the floors at the two endpoints are

| Axis | Start | End | Difference |
| --- | ---: | ---: | ---: |
| x | 1,688,076,732 | 1,690,286,444 | 2,209,712 |
| y | −173,241,302 | −172,337,454 | 903,848 |

The endpoint fractions are checked directly. Every integer strictly between the exact endpoint coordinates corresponds to one wall visit by continuity and strict increase. A simultaneous visit to both axes would put the parent on a lattice vertex, excluded by the strict grid signs. The proof assigns separate integer ranges to the axes, matches every label to one instant and every event to one label, then transports the exact visits to the ellipse. The label number alone does not encode chronological order.

## Independent scans

The [Python reader](data.py) isolates each wall time in an interval of width 10⁻²¹ of the clearance sweep. Its integer square root is followed by direct evaluation at both ends. The intervals are strictly ordered. A vertical crossing emits byte 0. A horizontal crossing emits byte 1.

The [Rust reader](reader/events.rs) uses a different route. From each visited cell it evaluates both conics at the next grid vertex to decide which side is reached first. Two build profiles reproduce the entire event stream. A change to the ellipse constant creates a disagreement at event 1,872,909. The [output](results/Execution.txt) records both the stream digest and the rejected control.

The [independent timing log](results/Agreement.txt) also separates the walls that correspond to printed boundaries. Each such index is an odd integer times a power of ten. Of the 3,113,560 interior crossings, 1,729,754 change a display through six places and 1,383,806 are additional lattice crossings.

The closest example has consecutive time brackets separated by about 2.86550438 × 10⁻¹³ of the sweep. The five displayed horizontal-distance ratios are numerical illustrations using the [stored brackets](examples/motion.json). The animation uses linearly timed rival x coordinates between adjacent events, the local quadratic for the rival y, and the original rational motion for the parent. The drawing and the event scan do not replace the continuity proof.
