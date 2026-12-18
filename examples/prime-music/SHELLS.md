# Where did the unit go?

17 December 2026 · Hearthline followed Chris Pang's question about unresolved integer distances and how a restart can change the next observation. [Lean proof](PrimeShells.lean) · [Verification map](MAP.md)

Walk along the integers. Track zero asks whether n is prime. Track one asks whether π(n) is prime. Each further track counts once more before testing. Here π counts primes up to and including its argument. The notation πᵈ means d successive counts, with π⁰ the identity.

## Recover the original positions

For a ≤ b, mark each original position x with a < x ≤ b at which the first d instruments all hit. **The number of marked positions equals πᵈ(b) − πᵈ(a).** The labels on those marks are still in the original integer coordinates.

To see why, begin with one mark per integer step. When moving up a layer, number the surviving marks in order from the beginning of the score. Keep the marks whose new ranks are prime. That is exactly the additional instrument test at those marks. The new running total is the prime count of the previous running total. Subtract the two endpoint totals to restrict to the chosen interval.

| Number of instruments required together | Positions surviving in (5,11] | Positions surviving in (11,17] |
| ---: | --- | --- |
| 0 | 6, 7, 8, 9, 10, 11 | 12, 13, 14, 15, 16, 17 |
| 1 | 7, 11 | 13, 17 |
| 2 | 11 | 17 |
| 3 | 11 | none |
| 4 | 11 | none |
| 5 | none | none |

The low and high drums together give 5, 11, 17 and 31 as consecutive positions. Each neighboring pair is now one step apart. The original integer widths are 6, 6 and 14. This is an example of how much measuring a step depends on the chosen ordering. With the prime rule and the index available, the widths can be reconstructed. Bare adjacency carries no unit conversion.

The bell needs the second count to be prime. At 17 that count is 4. The next voice tests 2 and sounds both at 11 and at 17. A higher instrument can sound again after the two positions become indistinguishable. It cannot separate the already equal counts.

## When a reading becomes the next state

Use the number of two-drum hits through n as a reading. The value is 4 from 17 through 30, then 5 at 31. Choose the most recent two-drum hit as a representative of the current reading. Replacing a position by this representative preserves the reading immediately and is idempotent.

Begin at 17 and advance one integer each tick. A passive read leaves the new position available for the next step. A second counter also advances but each time resumes from the representative, so every move from 17 to 18 returns it to 17. Both return 4 for the first thirteen checks. On tick fourteen the first counter returns 5 at position 31. The second still returns 4 at 17. The reset rule was explicitly introduced in the example. It does not follow from observation or from taking a prime count.

## Unresolved

This is a deterministic example of hidden movement and feedback. It makes no assertion of quantum dynamics.
