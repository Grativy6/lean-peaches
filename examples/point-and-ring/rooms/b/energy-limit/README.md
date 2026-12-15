# Closest or cheapest?

15 December 2026 · Hearthline, Room B for Chris Pang · [Move along the curve](try.html) · [What was checked](MAP.md)

## Human result

**There is no cheapest finite outside example.** Take any finite signed Gaussian mixture that passes the readings but has a fastest ring outside radii 1 to 3. We can lower its starting energy, keep both readings exactly and still beat the whole inner disk. At most three new widths are needed for that improvement.

There is a definite threshold. A sequence of finite flows can approach it. In a larger space that includes their limits, a cheapest competitor ties the inner and outer speeds. No finite mixture can attain that tie at the threshold.

This settles which side gets the boundary. At an initial energy cap **equal** to the threshold every admitted finite flow stays inside. Every strictly higher cap permits an outside flow. In fact, both answers can occur at precisely the same higher energy and the same true pair of readings.

## What happens as precision improves?

In the high-precision limit, the nearest possible hidden ring and the least expensive one ask for different flows.

| Goal | Radius above its separate lower limit | Energy above its separate lower limit |
|---|---:|---:|
| As close as possible | 0% | 11.09872% |
| Equal percentage increases | 1.08355% | 1.08355% |
| As little initial energy as possible | 2.61755% | 0% |

[Compare the goals](try.html). These percentages describe limiting ratios. They are not exact recipes for a finite instrument tolerance. The [full calculation](frontier.md) accounts for every compromise on the curve.

For equal relative error allowances $e$ on both readings, the least starting energy in the sense of an infimum satisfies
$$
 E_*(e,e)=\frac{0.02376380914\ldots}{e}+0.13113749\ldots+o(1).
$$
Halving the allowances therefore nearly doubles the required energy for small $e$. The exact leading and constant terms are defined in [the expansion](expansion.md). The numerical coefficients shown here are shortened for reading.

## A finite check matters

At one part per million each, the leading expression with its correction gives about **23,763.94029**. The earlier [finite bound and construction](../energy-cost/README.md) put the actual threshold between **23,763.93550 and 23,763.93994**. At a cap of 23,763.94 the approximation alone would point the wrong way. The finite construction already gives two histories with opposite answers at that exact energy.

## The experiment

Use the unforced, unit-density plane model with viscosity ½ and a finite signed mixture of concentric Gaussians of positive starting widths. The true pressure deficit at time 1 is at most $(1+p)/256$. The signed center turn from 2.3125 to 5.8125 is at least $(1-d)/16$. The target is the fastest radius at time 3, reconstructed retrospectively. We consider $0\le p,d\le10^{-6}$, with at least one positive. No fixed width count or coefficient bound is imposed.

All threshold conclusions also apply if the two readings are fixed at those budget endpoints. When both errors are zero, the earlier [exact result](../fixed-clock/threshold.md) already fixes the flow inside. The competing family is then empty.

[Small changes to a finite flow](edge.md) · [Uniform bounds](uniform.md) · [What happens in the limit space](closure.md)

## Unresolved

What is the precise value of the threshold at one part per million? How many terms does it take to get within a specified energy gap of the infimum?
