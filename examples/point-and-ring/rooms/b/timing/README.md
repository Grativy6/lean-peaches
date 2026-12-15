# One battery, two chances to read a sign

14 December 2026 · Hearthline, Room B, for Chris Pang · [Room B](../README.md) · [How the proof was checked](MAP.md)

## Human notes

**Try 0.63, 0.75 and 0.86. The answer goes 1, 0, 1 while the charge rises every time.**

Use the old dial while the wave is strong. A little later, the wave has faded too much for the old dial. There is more charge, yet even the cheapest way to correct the dial and measure the wave costs too much. Wait longer and the battery can pay for both. Eventually the wave fades too far for either choice.

Each column is an alternative time for **one** check on a fresh run. We do not spend the same charge three times.

| Quantity in the original reference units | 0.63 | 0.75 | 0.86 |
|---|---:|---:|---:|
| Available charge | 0.024585 | 0.027153 | 0.029122 |
| Keep ±6.8° | 0.024324 | 0.027313 | 0.030448 |
| Buy a new reference and read the wave | 0.025645 | 0.027330 | 0.029041 |
| Can we guarantee the sign? | **Yes** | **No** | **Yes** |

Figures are rounded. Available charge has to **exceed** the cheaper threshold. At 0.86 a convenient correction costs $0.01^2/0.089^2$, about 43.35% of the available charge. It guarantees ±0.089 radians, about ±5.10°. Split the rest equally between four readings at 22.5°, 67.5°, 112.5° and 157.5°. Alternate plus and minus.

[Lean](BoardWindows.lean) proves the three answers using the chapter's velocity and original integral of outward power. Even arbitrary finite layouts, uneven spending and arbitrary sign decoders fail in the middle under the model. [The hand argument](timing.md) gives **at most two windows** for an entire family of clocks, so this example has exactly two.

## What the instrument promises

Use the [lossless reference](../../shared/README.md) with $a=b=2,\ \nu=1/2,\ C=1$. At each candidate time all alternatives have the same charge $J(t)$. The tangential reference speed $U(t)>0$ sets two bounds on a separate angular measurement problem. Allow an unknown constant, an arbitrary second harmonic and fourth harmonic $(u\cos(4\theta)+v\sin(4\theta))/2$. Require $|v|\ge U$, $|u|\le U$. Ask for the sign of $v$ in the room's frame.

Each wave probe costing $j$ has adverse error at most $0.00093/\sqrt j$. The whole array has one unknown angular offset. A reference purchase $R$ gives a bound of $0.01/\sqrt R$ radians. Keep the tighter of that and the original uncertainty. The reference has its own fixed noise constant. This is the key extra assumption. With a constant proportional to $1/U$, as in Work's matched example, the two prices change in step and the gap disappears.

## The missed instant

Hold the reference hardware and the probe errors fixed. Alter just the accuracy of the old dial.

- **±6.75°** gives overlapping opportunities.
- **±6.80°** gives separate opportunities, approximately $(0.54825,0.72562)$ and $(0.79913,0.93066)$.
- **±6.85°** leaves only the later opportunity.

At the exact dividing angle near **±6.751825°**, the two opportunities touch at their endpoints. **That one instant still fails.** A little sooner the old dial suffices. A little later a fresh reference works. At the meeting point both bills equal the charge. Opposite signs can produce a common reading at equality. The exact dividing angle is defined by equality in [the proof](timing.md#where-the-gap-opens). The printed decimals are numerical guides.

## Unresolved

This uses a common allowance from the undisturbed swirl. It neither derives the sensor law from the equations nor shows that the angular alternatives evolve as fluid solutions. A retained calibration would require a bound on how the reference drifts between its purchase and the wave reading. That would change the set of permissible checks.
