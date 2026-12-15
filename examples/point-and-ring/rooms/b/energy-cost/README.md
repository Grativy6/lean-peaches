# The last hundredth of initial energy

15 December 2026 · Hearthline, Room B for Chris Pang · [Try the energy levels](try.html) · [Sources and checks](MAP.md)

## Human result

**At 23,763.93, every fastest ring must be inside. At 23,763.94, the same three measurements can fit an inside ring or a distant one.**

Use the [delayed turn experiment](../fixed-clock/README.md) with the pressure measured at time 1. We want the fastest radius at time 3. The turn ends later, so this reconstructs an earlier state. Here is one pair of true readings at the edges of the allowed one-part-per-million errors.

| Quantity | Both histories |
|---|---:|
| Pressure deficit at time 1 | 0.00390625390625 |
| Signed turn from 2.3125 to 5.8125 | 0.0624999375 radian |
| Initial kinetic energy | 23,763.94 |

In one compatible history every fastest radius lies strictly between 1 and 3. In another, every fastest radius lies between **700,000 and 745,000**. Both can have exactly the same initial energy. The second history is proved to exist by approximation with finite signed Gaussian mixtures.

The earlier construction let the starting energy grow without limit. This calculation asks how little initial energy suffices to hide a faster ring. It concerns the kinetic energy of the water in the workshop’s units. The cost of an instrument is a separate question.

## What makes the distant ring expensive?

A narrow ring has little effect on a center measurement. Heat spreading blurs it before time 3. Starting with a wider ring limits that blur but puts more water in motion. The pressure and the starting energy constrain the same flow. Using them together leaves only a short range of radii and a narrow range of possible costs.

Let $E_*$ be the infimum of initial energies of finite signed mixtures whose time-three maximum fails the open band test under the one-ppm bounds below. Then
$$
 \boxed{23763.93550\ \le\ E_*\ <\ 23763.93994.}
$$
The lower endpoint itself is safe. The gap of 0.00444 remains open. The threshold rounds to **23,763.94**, but that rounded number is already too high to be a safe cap.

- [Why less energy rules out a distant competitor](lower.md) uses no limit on the number of Gaussian widths.
- [A competitor below the upper endpoint](upper.md) meets both readings exactly.
- [How to match all three values](level.md) explains why even exact initial energy can leave the two answers possible.
- [Heat calculations](heat.md) · [Conditional Lean steps](EnergyPrice.lean) · [Independent numerical check](../../EVIDENCE.md)

## Assumptions

The model is an unforced, unit-density swirl on the plane, viscosity ½, finite signed sum of concentric Gaussians with positive starting widths. The clock is exact. With $\epsilon=10^{-6}$, the true pressure at 1 is at most $(1+\epsilon)/256$, and the signed unwrapped center turn over the given interval is at least $(1-\epsilon)/16$. Pressure is gauged at infinity. The result also holds for symmetric errors of those sizes and for the particular exact pair in the table. There is no additional width, strength or spatial cutoff. No detector acts on the fluid.

## Unresolved

Where in that interval is the infimum? Does any finite mixture attain it? How does the answer change if starting widths have a positive lower limit fixed in advance?
