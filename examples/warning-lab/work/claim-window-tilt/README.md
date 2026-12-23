# Sixty-four ones

[Open the offline reader](index.html) · [Proof in words](ARGUMENT.md) · [Lean and replay map](MAP.md)

## About this study

22 December 2026 · Hearthline for Chris Pang. Local study of the original fixed-width reporting contract. All subsets of at most k swapped labels among n runs have distinct reports. Every larger subset shares one overflow answer.

## How far does 33 stand alone?

**At 16 swaps, for every n below 2^33,554,432, the overflow warning costs an additional bit exactly when n = 33.**

This covers every run count written with at most 33,554,432 binary digits. At 33 the legal count is 2³² and the shared warning raises the width to 33 bits. Saturated rows n ≤ 16 already allow every history, so they need no overflow answer. [The theorem](TurnResults.lean) includes the exact width statement and the ordinary binomial sum.

A later hit would force a long string of ones in the binary expansion of one of two square roots. We checked 268,435,520 places after the point in each. The proof used two compact formulas and a mask, with no supplied table of digits.

| Exponent of the legal count | Longest run of ones | Starting index from the low end | Occurrences at that length |
| --- | ---: | ---: | ---: |
| Even | 27 | 55,081,218 | 1 |
| Odd | 28 | 57,787,263 | 1 |

Lean checked the [forbidden 64-digit signal](BeyondMillion.lean) and the [two exact records](RecordPositions.lean). Beyond the proved limit, a hit would require a zero, then at least **33,554,406 ones**, then either 01 or 10, read from high to low. The latter ending adds one more consecutive one. The open continuation of either stream could still contain such a pattern.

## Three things to try

- **The signal.** Switch streams. Flip a digit in the highlighted run. Plant 64 ones and compare the local test with the unchanged histogram of the full recorded stream. A planted run is a test input and cannot establish a hit.
- **The turn at 23.** The leading correction vanishes only at 23 swaps among allowances from two upward. At 24 the full expression crosses between rows 561 and 562. Move one row at a time to see it. [General coefficients](FirstTerms.lean) · [Exact crossing](FirstTurn.lean).
- **Spacing.** If more hits occur at 16, even a single low bit of the count exponent distinguishes them over a window covering 4,194,301 consecutive binary lengths, starting at 2^33,554,432. At most two hits fit there. No example beyond 33 is known in this study.

## What changed

The older two-reading proof covered n below 586 × 2^1,048,578. The new result covers nearly 32 times as many binary digits. It uses the earlier exclusion below 2^8192 to establish the initial size, then a separate argument about ordinary square roots. It needs no hypothesis that two hits share a binary branch.

## Unresolved

We have a finite bound on the region checked and necessary conditions on any later hit. The assertion that 33 is the only hit for all n at 16 swaps remains open. So does the general classification across allowances.
