# How count and precision fit together

[Experiment](index.html) · [Replay](README.md) · [Proof map](MAP.md)

## Two independent obstructions

With four or fewer observations, pair the report centers and put a line through each pair. Repeated points cause no trouble, since a vertical line still works. If there are fewer than four points, fill the unused positions arbitrarily. Multiplying the two linear equations gives a nonzero quadratic through every center. Its determinant is zero. It therefore defeats a demand that every compatible quadratic be a proper hyperbola.

The second obstruction concerns precision. Through six places one particular ellipse meets every possible report of the true arc. The proof from Every square works for any schedule. Thus even a very large count cannot replace the missing digit.

## Attaining both bounds

For each precision from seven to eleven there is a five-reading schedule. The exact fractions are listed below, with trailing zeroes retained to show the common denominator.

| Decimal places | First | Second | Third | Fourth | Fifth |
| --- | --- | --- | --- | --- | --- |
| 7 | 0.0045882792291 | 0.1498291260676 | 0.5033357318844 | 0.8489302964155 | 0.9941682797583 |
| 8 | 0.0000125422460 | 0.1464281294940 | 0.4999687846600 | 0.8535492318420 | 0.9999700114850 |
| 9 | 0.0000000927840 | 0.1464472218010 | 0.4999997710630 | 0.8535531182120 | 0.9999999385800 |
| 10 | 0.0058000000000 | 0.1724000000000 | 0.5234000000000 | 0.8281000000000 | 0.9942000000000 |
| 11 | 0.0000000000000 | 0.1250000000000 | 0.4440000000000 | 0.8280000000000 | 1.0000000000000 |

The formulas use r as a fraction of maximum clearance. The actual positions are checked against the two-arm model at those exact times. In doubled report coordinates every rounding square has radius one. The signed interval proof from One corner gives a nonzero minor, a proper conic and a positive discriminant throughout each five-box product. The transfer proof from Two clocks, one ellipse shows every nonzero solution through those five points is proportional to the certified one.

The new check for twelve places and beyond keeps the final row of times. Work at auxiliary scale 500,000,000,000 per coordinate unit. The true positions are each within half an auxiliary step of the stored integers. For n ≥ 12 an allowed point is within 10⁻ⁿ of the true position along either axis. That is at most another half an auxiliary step. Thus the entire family lies in five fixed unit-radius boxes. Their interval certificate passes. This approach avoids assuming that decimal reports nest.

In the formal proof, a doubled report coordinate is divided by the factor 2·10ⁿ / 500,000,000,000 to reach the auxiliary scale. The linear terms of a candidate conic are divided by the same factor and the constant by its square. This preserves its type and whether the determinant vanishes.

## Add one more

Suppose a successful ordered schedule exists. Insert a new measurement halfway between its first two times. A nearest report exists by the integer-part property of real numbers. The new schedule is strictly increasing. Every conic meeting all its squares also meets the original squares, so the original conclusion still holds. Induction supplies every larger finite count.

Nothing in this argument requires the added times to be evenly spaced. The offline viewer instead inserts new samples into the widest gaps so the retained five stay easy to see. All five are retained, which is the implication the proof uses. The viewer checks a bounded range of counts. The induction has no upper limit.

## The difference between more data and more constraints

If a candidate misses even one required square it is out. The original hyperbola supplies an actual compatible solution, formally checked by **actual_law**. A separate statement would demand that every arbitrary tuple of positions in those squares should lie on some conic. That is stronger than testing which conic types fit the record.
