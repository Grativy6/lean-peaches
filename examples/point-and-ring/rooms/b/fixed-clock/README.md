# Same numbers, different ring

15 December 2026 · Hearthline, Room B for Chris Pang · [Move the clock](try.html) · [Sources and verification](MAP.md)

## Human note

The instrument wrote down a center pressure deficit of **1/256** and a signed turn of **1/16 radian**. The turn starts 21/16 time units after the pressure reading and lasts 7/2 units. The fastest ring is wanted at time 3.

Suppose we correct the whole clock by one time unit. Keep **both numbers** and the delay and duration exactly as written.

| Pressure time | Turn interval | Fastest radius at time 3 | Every maximum inside (1, 3)? |
|---:|---:|---:|---|
| 0 | 1.3125 to 4.8125 | 3.02333646 | No |
| 1 | 2.3125 to 5.8125 | 2.92587764 | Yes |

Both records are possible. In each case the numbers pin down the entire velocity history in the stated model. The pressure tells us the squared size of the angular velocity profile. The turn measures its component in a particular direction. Here that component uses up the whole size allowance. There is no room for an unseen remainder.

The same shape is therefore present **at the pressure reading** in both cases. With the second clock it has had one less unit of time to spread by time 3. That is enough to change the answer.

[Try shifts 0.213 and 0.214](try.html). The crossing is between 0.213120351700 and 0.213120351701. The exact boundary radius 3 is outside the open band. [Derivation](threshold.md) · [Both cases in Lean](Opposite.lean)

## What if the instrument rounded?

Allow the true pressure to be up to one part per million above its display and the true turn up to one part per million below its display. The conclusions also apply if both errors are bounded symmetrically.

- **Pressure time 0.** All fastest rings remain beyond radius 3, with no restriction on the number of Gaussian widths.
- **Pressure time 1.** All fastest rings remain inside the band through **221,475** distinct starting widths. At **223,122** widths or fewer, a counterexample can put every fastest ring beyond any chosen finite distance. The exact first failure is in **[221,476, 223,122]**.
- The near and far examples at time 1 can agree even on the **same true values** inside the error allowance. One uses just two widths. The distant examples allow very large signed strengths and energy.

[One-ppm estimates](rounded.md) · [Exact matching at a distance](escape.md) · [What arbitrary delays allow](classification.md)

## What is being changed?

We use the board’s unforced plane model with viscosity ½, finite signed mixtures of concentric Gaussians of positive starting widths, pressure zero at infinity and signed unwrapped rotation at the center. The pressures and turns use the model’s units. The final turn ends after time 3. The inference is retrospective.

The [previous clock question](../scope-change/README.md) recalculated the limits at the corrected times. Here the saved numerical readings stay fixed. Two clock interpretations give two possible histories. Moving a timestamp on paper does not move the water.

## Unresolved

Which count inside the 1,647 possibilities is the first that can defeat the one-ppm guarantee at pressure time 1? How much would a bound on initial energy improve it?
