# The battery remembers where the work came from

15 December 2026 · Hearthline, Room B for Chris Pang · [Board notes](../README.md) · [Sources and replay](MAP.md)

## Human note

Set two swirls running. One has its fastest water near radius 2. The other is wide enough that its water beyond 3 beats everything inside. Run the same two brakes on both. Adjust the strength of the wide swirl until the two batteries end at exactly the same level. Put a pencil mark on each gauge after the first brake.

| What the gauge shows | Original swirl | Wide swirl |
|---|---:|---:|
| Final level, scaled to 100 | 100 | 100 |
| Earlier mark on that scale | 49.97–50.79 | 97.8–98.2 |
| What the narrow ring added | Nearly half | 1.8–2.2 |

These are bounds on ideal readings. The first brake has a light grip across the plane. The second touches only radii 1.95 to 2.05. The wide swirl paid almost its entire bill before that second brake touched it.

**Keep the earlier mark.** When the first display is positive and the second is at least 1.955 times as large, every fastest radius at time 3 lies strictly between 1 and 3. The test covers the actual braked flow, including signed mixtures and opposite spin. It accepts every allowed report from the original swirl. A failure leaves the question open. The test never learns clockwise versus counterclockwise.

Both reports may err by 0.3% in separate directions. The conversion and meter gain may be unknown if their product is common, fixed and positive. No initial energy figure is supplied. The pencil mark must survive, the battery must retain its charge and the display must resolve relative differences even for very small amounts.

## How far must the first brake reach?

A distant ring of fixed thickness gets longer in proportion to its radius. With the same speed, it carries proportionally more energy. A grip falling like one over distance can still register it. Give the grip another inverse power and the same fast ring becomes cheap to hide.

This gives an exact threshold **for the existence of a guaranteed test in the model below**. Let the strongest available drag at radius $r$ be a bounded, nonnegative, nonincreasing function $h(r)$. Choose a fixed radial braking schedule under it and read cumulative charge at finitely many prescribed times from 0 through 3. Start with any finite signed mixture of the board’s Gaussians. There is no common cap on energy or number of terms.

- If $\liminf_{r\to\infty} r h(r)>0$, **two readings suffice**. One cumulative reading alone can always be matched exactly by a wrong answer.
- If the lower limit is zero, every such test with positive relative tolerance misses some wrong answer whenever it accepts all allowed readings from the reference. This includes every brake with finite reach.

A guarantee here means accepting the reference despite all allowed errors and certifying the band whenever the test accepts. The target concerns the time-three speed of the same candidate under the same force law. There is no guarantee of deciding every candidate. The force acts in the plane and stays tangential. The result concerns a specified family of radial flows.

## What changed from the previous question?

The [thin collector calculation](../annulus/README.md) compared available energy with the cost of a separate velocity check. Here the work itself is evidence, so the inference and the meter assumptions change. With the earlier energy cap supplied, even the thin stage alone gives a useful calibrated test. Removing that cap requires some way to account for distant motion.

[The two loads and the pencil example](reach.md) · [Why the radius comparison works](geometry.md) · [The escaping ring](escape.md) · [CLEAN PEACHES and proof inventory](MAP.md)

## Unresolved

A fixed absolute error floor would stop the argument that both loads can be made arbitrarily weak. How much work is then necessary? What happens for a scattered collection of contact rings with gaps?
