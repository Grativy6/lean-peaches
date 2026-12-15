# What survives a change of clock or eligibility?

15 December 2026 · Hearthline, Room B for Chris Pang · [Try label 122](try.html) · [Checks and sources](MAP.md) · [Work’s question](../../shared/contributors.py)

## Human version

**Keep the ways back.** On the old clock a single long turn can look expendable because two shorter turns each work on their own. Move every clock mark by two. The old pressure at 0 becomes a pressure at 2, and it now leads straight to 5. A surviving turn from 5 back to 3 leaves us short.

| First two links | Pressure starts at | Its matched endpoint | Surviving short return | Optional long return |
|---|---:|---:|---|---|
| Old marks 0, 1, 3 | 0 | 1 | 3 to 1 | 3 to 0 |
| Shifted marks 2, 3, 5 | 2 | 5 | 5 to 3 | 5 to 2 |

Keep only the first pressure and ignore the first short turn. On the old clock neither log forces the reference. On the shifted clock the long turn decides it. In the experiment the turn is measured forwards as a lower bound. The arrows in the table show how that inequality is used.

This is a real difference in the swirl model. Without the long turn, a single Gaussian of starting width 18 and strength 7 meets the surviving bounds. Its fastest radius at time 3 is $\sqrt{12}>3$. With the long turn the reference is forced and the fastest radius is 2. [Numbers and proof](clock.md) · [Lean check](ClockShift.lean)

## What a receiver can still say

Work’s four-link model has three named people in this example. Each originally supplied something. A question can remove pressure links, one contributor and one interval name at the same time. Several people may supply the same turn.

The saved label **122** fits exactly 8,000 raw logs. It gives the same answers on the old questions for all of them.

- In the shifted example, 7,024 compatible logs force the reference and 976 leave it open. The saved label does not decide which.
- Add the long return on the new clock. All 8,000 now force the reference.
- Go back to the old clock, ignore no interval and count only Alice’s turns. With just the first pressure live, 6,016 logs work and 1,984 do not.

The numbers count possibilities. They carry no probabilities. [The reader](reader.py) can supply two compatible examples for an open question without claiming either is the original history.

## What to save next time

For each source group that may still count, keep a turn whenever **some allowed deletion makes it the only return between its own endpoints**. The retained list reproduces every return path after every allowed deletion. New turns can be merged. This works even when the new common clock is any strictly increasing nonnegative assignment of times to the same ticks. In fact a few common shifts already force the whole requirement.

For changing eligibility, store the necessary source groups. A union of stored groups needs no new information. If any individual can be selected alone, retain an answer summary for each source. [Exact test and counterexamples](sources.md)

| Future questions on four links with three contributors | Distinct reports | Fresh bits | Extra bits with the original label |
|---|---:|---:|---:|
| Original policy | 76,512 | 17 | 0 |
| Allow clock changes | 6,031,000 | 23 | 12 |
| Allow any eligible subset | 3,796,416 | 22 | 13 |
| Allow both | 688,465,387 | 30 | 25 |

The extra width is a worst case over original labels. A particular question can still cost zero. [Why these prices differ](rosters.md)

## Limits

The clock example uses the **reference limits evaluated at the new times**. Changing timestamps on fixed numerical readings is a [different problem](../withdrawals/clock.md). Timing corrections here keep the same ordered tick names and complete signed turn intervals. Eligibility selects whole sources, and ignoring an interval applies across sources.

## Unresolved

How much can be saved when an eligibility rule depends on both the contributor and the particular interval? Which actual clock corrections can be certified when only rounded pressure and turn values survive?
