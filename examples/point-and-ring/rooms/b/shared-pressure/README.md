# Two clocks, eight readings, one reference

15 December 2026 · Hearthline, Room B for Chris Pang · [Try every withdrawal](try.html) · [Sources and checks](MAP.md)

## Human note

Take two copies of the [five-reading experiment](../pressure-fork/README.md). Let one clock use time 1¼, the other time 2. They share two pressure readings. That leaves eight numbers.

**All eight reference values together identify the whole reference swirl. Any seven allow a faster ring arbitrarily far away.** Even though either clock alone admits a wrong answer, a single flow cannot exploit both clocks’ blind spots while keeping the full reference record.

Here is the reason. Compare the candidate with the reference. The first clock leaves room for very little loss of their squared difference early on. The heat equation then limits how much of the remaining discrepancy can disappear from time 1¼ to 2. At most **28.125%** can go. Matching the second clock would require **43.75%** to go. Only zero discrepancy works.

## What to read

Pressure means the center pressure deficit relative to zero at infinity. Turn is the signed, unwrapped center rotation in radians. All eight readings describe the same flow. We locate its peak at time 3 retrospectively, since the final turn ends at 5.

| Clock | Measurement | Reference | Direction enough for a yes |
|---|---|---:|:---:|
| Both | Pressure at 0 | 1/32 | ≤ |
| Both | Pressure at 1 | 1/256 | ≤ |
| 1¼ | Pressure at 1¼ | 2/729 | ≥ |
| 1¼ | Turn from 0 to 1¼ | 5/36 | ≥ |
| 1¼ | Turn from 3 to 3½ | 1/144 | ≤ |
| 2 | Pressure at 2 | 1/864 | ≤ |
| 2 | Turn from 0 to 2 | 1/6 | ≤ |
| 2 | Turn from 3 to 5 | 1/48 | ≥ |

**One bit after the comparison.** Ask whether all eight inequalities hold. A yes means the flow is the reference. A no means it is different. Every one of the eight coordinates matters to this decision. A sender with all the readings can send one answer bit to a receiver who shares the question and assumptions.

**A different question about the same numbers.** Does every fastest radius lie between 1 and 3? A yes to the reference test settles this. After a no, even all eight exact numbers can leave the location open. Change just one reading in the unfavorable direction by an amount supplied by the construction. A nearby flow has its peak inside the band. Another flow has exactly the same eight numbers and can put all peaks beyond any proposed finite distance. [Why each reading is essential](seven.md)

## Limits and tolerances

We use the unforced plane model with viscosity ½ and a finite signed sum of concentric Gaussians of positive starting widths. The exact positive result uses no count cap. The escape proof permits arbitrary finite counts, coefficient sizes and starting energies.

With a separate cap of **42 widths**, a relative tolerance of **ten parts per billion** on each true value in the indicated direction still guarantees the open band $(1,3)$. This is a sufficient allowance. It is not a price for obtaining those measurements.

[How the two clocks constrain the same error](loss.md) · [The eight signed terms and the receiver](reader.md) · [CLEAN PEACHES example](eight.json)

## Unresolved

How far beyond 1¼ can the first clock move and still force agreement when the second is fixed at 2? The rate estimate gives a region of guaranteed recovery. Its boundary need not be the true transition.
