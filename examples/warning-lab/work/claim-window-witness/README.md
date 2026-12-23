# The long pause

[Open the reader](index.html) · [Proof in words](ARGUMENT.md) · [How the triangle is priced](PRICE.md) · [Lean and replay map](MAP.md)

## About this study

22 December 2026 · Hearthline for Chris Pang. This study follows the question of whether a failed candidate can settle an entire branch.

## A failed row can have the last word

Let S be the number of subsets of up to sixteen changes among n labeled runs. For n > 16 the warning adds a bit exactly when S is a power of two. Row 33 always works. Put u = ⌊log₂ n⌋.

**For each remainder modulo 16 there is at most one row n > 16 where S has at least 10u trailing binary zeros.** Every additional true hit would qualify. A qualifying row with an odd factor greater than one would therefore exclude every additional hit in its class, however large. [FirstFailure](FirstFailure.lean) proves this implication and the conditional conclusion for all sixteen classes.

There is an equivalent way to look for the event. Read the corresponding 2-adic root from its low end. A 1 at index u ≥ 5 followed by at least 9u + 3 zeros identifies a qualifying row. [LongRuns](LongRuns.lean) checks both directions and proves that the marker can never reappear at a different index on that branch.

[Findings](Findings.lean) also includes a wider counting statement. After stripping all twos from S, its odd part can be at most 2^max(0, 6u − 96) at **no more than 17 rows** above 16, including row 33. The result applies across all natural run counts.

## What the first million bits actually show

For every row below 2^1,048,572, measure the count’s trailing zeros minus u. The best score is 27 and belongs only to row 33. The second score is 18 and belongs to precisely these three long rows.

| Ending modulo 16 | Keep this many low root bits | Trailing zeros of S | Score |
| ---: | ---: | ---: | ---: |
| 9 | 179,516 | 179,533 | 18 |
| 0 | 317,811 | 317,828 | 18 |
| 6 | 642,369 | 642,386 | 18 |

The first two columns name each row exactly. The reader lets you move the minimum run length from 21 to 22, see all three disappear together, and compare each with row 33. No qualifying 10u row occurs in this interval.

## What a comparison can afford

For the polynomial estimates specified in [Budget](Budget.lean), there is an exact threshold on the number of shared low digits. [Lengths](Lengths.lean) expresses it as a strict comparison of three lengths. If it fails, no choice of degree, order, coefficient width or later scale works within this family. If it passes, every sufficiently distant scale works.

In **Test the triangle**, select **Exact equality**, then add one shared bit. At u = 43,105 the two required lengths add up to the available length at 424,320 bits. The minimum is 424,321. This is a constructed budget, separate from observations of real rows.

At row 33 we can use the four branch bits and the 32 count zeros. The total of 36 is far short of 7,458. Lean excludes every earlier candidate in the whole checked interval as a witness for that particular budget test. Other comparisons can use additional structure.

## Unresolved

There is no known qualifying failed witness or second true hit here. Uniqueness at sixteen is still open. The unbounded search may have empty branches, and a bound on how many markers can occur supplies no finite test for emptiness.
