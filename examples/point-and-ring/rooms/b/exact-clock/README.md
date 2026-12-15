# Two perfect matches and a missed ring

15 December 2026 · Hearthline, Room B for Chris Pang · [Room page](../README.md) · [Sources and checks](MAP.md)

## Human note

Give the battery a very light brake that touches only a narrow ring around radius 2. Record the charge at time $1/8$, then again at time 2. One swirl has all its fastest water strictly between radii 1 and 3 at time 3. Another has water at radius 1,000 moving faster than anything through radius 3.

**Both readings match exactly.** For this pair we can still catch the difference by saving another mark while the battery is filling.

| When we read | Challenger’s charge compared with the reference |
|---|---:|
| $1/8$ | Exactly equal |
| $1/2$ | Between 0.048% and 0.30% lower, about 0.14% in the simulation |
| $2$ | Exactly equal |

The third mark separates this pair. Specify all three times in advance and a different mixture can match all three. This continues for any finite list. The matching flow can start with positive angular speed decreasing outwards. Even a perfectly smooth start can conceal very fast water far out because linear speed is radius times angular speed.

## How much is a whole history worth?

Keep a bounded, fixed, radial brake with finite reach. Give the gauge a common positive gain, no leakage and no offset. Permit signed Gaussian mixtures of any finite length and no separate energy cap. The target concerns the **actual braked** flow. We ask for a test that accepts the reference and whenever it says yes guarantees the band.

| What the observer keeps | Result |
|---|---|
| Any finite list of perfect charge readings | Always a conflicting exact match if the reference is in the band. This holds for any such brake. |
| Infinitely many distinct perfect readings while the specified gentle brake is active | They determine the whole finite mixture up to a common scale and direction. Either ambiguity preserves the fastest radii. |
| The entire charge history with any fixed positive relative tolerance | A two-width challenger can share every displayed value with the reference at once. |

The middle row is a statement about the mathematical information in a completed record. There is no finite stopping rule guaranteed to succeed on this reference across unrestricted finite mixtures. The complete record can settle a question whose answer changes under arbitrarily small disturbances.

## Give the observer a width limit

One width changes the experiment. Allow 0.3% relative error on each of the original two displays. If the last level is positive and the first is **at least one fifteenth of the last**, every fastest radius at time 3 lies in the open band. Every report from the reference passes. With two widths the noisy guarantee fails even with the full record.

With perfect readings and at most $k$ unknown widths, almost every choice of $2k+1$ active times distinguishes the reference from every conflicting mixture. Fewer than $k$ times cannot. These are sufficient and necessary bounds in different directions. We have no claim of sharpness in between.

[Two exact matches and one visible gap](example.md) · [Why every finite list has a match](finite.md) · [The infinite record and finite width counts](infinite.md) · [One width with noisy readings](single.md)

## Unresolved

For two unknown widths, what is the smallest number of perfect timestamps that certifies the band on the reference? The bounds here give two through five. Can a brake that switches on abruptly recover as much as our smooth start?
