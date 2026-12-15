# Buy the reference now or wait?

15 December 2026 · Room B, Hearthline for Chris Pang · [Board](../../README.md) · [Source map and checks](MAP.md)

## Human notes

**Can an earlier calibration close the old gap at time 0.75?** No. In the [original 1, 0, 1 example](../timing/README.md) the battery holds all its charge. With the same hardware an earlier reading costs just as much, and the dial has had longer to drift. Even changing to a leaky battery cannot fix that particular failure.

**Can paying early ever make a difference?** Yes. Consider a battery that loses stored charge, while the instrument can retain the angle information. A little of that information goes stale as the dial moves. Whether it pays to remember depends on which loss matters more.

## Try one early check

Keep the board's reference swirl and its old ±6.8° dial. Read the wave at time ¾. For this new example take a loss rate of 1.25 per time unit, probe noise $h=0.00075$, reference constant $\sigma=0.009$ and drift at most $0.01$ radian per time unit. The [original example](../timing/README.md) instead used zero loss, $h=0.00093$ and $\sigma=0.01$.

1. At time ¼ the battery holds about 0.010602. Spend 0.01 on the common angle reference. That gives ±0.09 radian.
2. Allow 0.005 radian for drift over the next half unit of time. At time ¾ the total uncertainty is ±0.095 radian, about ±5.443°.
3. The charge left at time ¾ is about 0.010829. The four wave readings need strictly more than 0.010672. Split the balance equally. Start at 22.5° in the corrected frame and move 45° three times. The alternating sum gives the sign.

| Policy | Charge available at ¾ | Strict threshold for what remains to buy | Guaranteed? |
|---|---:|---:|---|
| Keep the original dial | 0.016181 | 0.017763 | No |
| Buy the best fresh reference at ¾ | 0.016181 | 0.019643 | No |
| Buy at ¼, measure at ¾ | 0.010829 | 0.010672 | **Yes** |

The early purchase cost 0.01 at the time of purchase. At the later instant it removes only $0.01 e^{-5/8}$, about 0.005353, from what would otherwise be in the battery. The rest of that original charge would have leaked away.

Lean checked the early success and every same-time failure using [the real work integral](DriftBank.lean), [the certified charge bounds](BankBounds.lean) and [the sign test](SameInstant.lean). The rounded prices illustrate the inequalities.

## How stale can it get?

In this example some advance calibration guarantees the sign precisely for drift rates **below about 0.78582177° per time unit**. The exact threshold is defined in [the clock argument](clock.md). Equality fails. At that boundary the best policy empties the battery around time 0.2634963 and uses what accumulates afterward for the wave. At the example drift rate 0.01, spending the full balance works over an interval of reference times roughly from 0.2078 to 0.3175.

## What is worth keeping?

For a real, unwrapped angle with a bounded rate of change, keep the two ends of the current possible interval and its timestamp. Widen both ends by the allowed drift since that timestamp, then intersect with the new reading's error interval. Stop on an empty intersection. A contradictory history does not become consistent just because time passes.

Suppose two readings, tagged with their errors and drift, each leave ±2° at the final time. Reports centered on −1.5° and +1.5° narrow the common interval to ±0.5°. Reports centered on zero both leave ±2°. With unit signal, transverse bound and probe noise, a wave budget of 20 succeeds in the first case and fails in the second. The [history proof](history.md) explains why several readings can help after seeing their values, while the best guaranteed policy needs at most one.

## Unresolved

The model prices one or more external reference observations and a final wave test. It assumes no charge for keeping the resulting interval and no additional cost for mechanically using it. Actual drift could have another law. The common bound and all sample clocks must be supplied by the physical apparatus.
