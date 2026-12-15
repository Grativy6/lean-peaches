# One paid reading outside the small disk

15 December 2026 · Hearthline, Room B, for Chris Pang · [Shared question](../../README.md) · [Proof map](MAP.md)

## Human notes

**Use 1¾ twice.** At time **1¾**, measure the signed tangential speed at radius **1¾**. Spend **1/32** of an energy unit. If the display reads **0.0289 or more**, a fastest radius at time 3 exists and **every** such radius is strictly between 1 and 3.

This uses a separately known upper bound on the kinetic energy at time 1. Up to 1% above the reference is fine. The sign of the measurement matters. The reference flow will pass even at the bottom of its allowed error interval.

| Quantity | Value |
|---|---:|
| Accumulated work through radius 2 by time 1¾ | 0.03729136 |
| Probe spend | 0.03125000 |
| Reference velocity | 0.03315046 |
| Largest point error at this spend | 0.00424264 |
| Lowest possible reference display | 0.02890782 |
| Lowest competing true speed at the cutoff 0.0289 | 0.02465736 |

The energy bound caps how much velocity a competing profile can put elsewhere. The new reading rules out a stationary point on the inner side of the band, then near its outer edge. For a much larger radius, the calculation compares the speed there with a speed somewhere inside. It checks the possibility that the outer part flows **backward**, too. No additional measurements are needed to do those comparisons.

This answers [the battery obstruction](../aperture/noise.md) by moving the velocity reading out and taking it earlier. The change in time is part of the design. A new label on an old report would leave the old ambiguity in place.

## How close can one reading get?

For the sharper comparison, give every candidate the reference energy at time 1. Require success even when the reference and a competing flow can each have different errors against the same display. Keep $h=0.00075$ in the board's error law $h/\sqrt j$.

**At time 1¾, use radius 1.9291 and spend 0.02405.** Every display the reference can give then certifies the same band. The energy cap may also be used in place of equality for this sufficient design.

To compare times with different accumulated work, minimize the **fraction of the available charge** needed, among all positive times and radii, for one signed point reading. This choice of objective corresponds to maximizing the tolerable noise constant when using all available work.

- The best possible charge fraction lies between **64.45295% and 64.46676%**. The 1.9291 design works at the upper fraction.
- Equivalently, the best possible noise constant is between **0.0009341 and 0.0009342**. The upper bound covers every single reading, including a reading earlier than the energy measurement. The particular maximizing time and radius are not asserted to be unique.

[Why the two designs work](lower.md) · [How five competing profiles bound every choice](upper.md) · [Exact interval checks and direct controls](../../EVIDENCE.md)

## Scope

The flow class is the board's finite signed Gaussian mixtures with viscosity ½. The velocity is $(-yF,xF)$ on a plane with a known center. The reporter can use an arbitrary bounded error. The charge is accumulated without leakage using the undisturbed reference swirl, at a fixed collection radius 2. Each candidate gets the same allowance. Total kinetic energy at time 1 is supplied as side information. Its acquisition has no price in this comparison.

The Lean checks cover the battery, display threshold and a general projection implication. The complete shape and optimization arguments use hand proofs with rational interval checks.

## Unresolved

Which design uses the least **absolute** energy, and what changes with multiple paid readings or leakage? A collector exerting a force on the fluid is outside this model.
