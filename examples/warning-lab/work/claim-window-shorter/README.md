# One per root

[Open the offline reader](index.html) · [Follow the proof](ARGUMENT.md) · [Inspect sources and replay](MAP.md)

## About this study

22 December 2026 · Main-room Hearthline for Chris Pang. The main room uses Room A’s proof of separability, the earlier binary-root work and the original fixed-width reporting contract.

## What changed

There are n labeled runs. If at most k are changed, the report must name the exact subset. A single extra answer covers every violation. We call n a **hit** if the warning increases the minimum fixed width. Equivalently n > k and the number of legal subsets is a power of two.

**For every allowance from 16 through 64, the only hit below 2^32770 is the halfway row 2k + 1.** We can also bound the number of hits across the entire infinite range.

| Allowance | Known hit | Maximum number of hits, including halfway |
| --- | --- | --- |
| Odd k from 17 to 63 | 2k + 1 | 1, by the earlier odd proof |
| 46 | 93 | 45 |
| Every other even k from 16 to 64 | 2k + 1 | k + 1 |

For example, at 22 swaps there are at most 23 hits over all run counts. We know row 45. At 64 swaps there are at most 65 hits. We know row 129. A ceiling leaves room for further exclusions.

The older individual screens at 16, 18, 20 and 46 already covered longer intervals. This chapter supplies a uniform overlap and covers additional allowances. The [combined theorem](Through64.lean) distinguishes the finite prefix from the unbounded ceiling.

## An earlier start for every k ≥ 16

Put p = ⌊log₂ k⌋, u = ⌊log₂ n⌋ and let T be the starting exponent. From u ≥ T onward, each hit needs a distinct binary root of the cleared counting polynomial. Room A’s lost roots lower this ceiling one for one.

| k | Previous T | New T |
| ---: | ---: | ---: |
| 16 | 23,405 | 5,168 |
| 18 | 26,317 | 5,808 |
| 20 | 29,749 | 6,448 |
| 22 | 32,713 | 7,088 |
| 46 | 102,674 | 16,982 |
| 64 | 222,850 | 26,684 |
| 1,024 | 81,823,746 | 622,676 |

The new T is (48p + 128)k + 6p + 24. It is at most 48k(p + 3), and at most 8/k times the previous sufficient exponent. Both estimates are proved for all k ≥ 16.

**Even a near miss uses up a root.** A row qualifies for the new bound if its legal count ends in at least ⌈31ku/32⌉ zero bits and u ≥ T. That includes every hit in this range. Two such rows cannot share the low address at the first width that separates all roots. This strengthens the statement while requiring fewer initial digits.

## The shorter test wins

Select row 524,305 with 24 swaps. Two tests reduce it to rows 21 and 18. On either smaller row, every subset fits, so the reduced count automatically looks like a power of two. The 13-bit test reduces to row 81. Its count remainder is 5,695 and rules out a hit.

Across 998 branches the finite calculation examined 14,970 positions, including repeats. There were 12,272 distinct pairs of allowance and run count. Of 11,329 positions outside saturation and halfway, 82 passed the first test and 29 passed the second as well. The third eliminated all 29. The reader lets you try every one and compare it with the known halfway hit.

## Pass all three and still be wrong

[Uncover one more bit](index.html#edge). A separate 24-swap example has a 4,200-bit count that matches 2^4199 at all three remainders, the first 84 bits and the last 42 bits. The next digit on either side exposes the difference. We chose the last 42 digits deliberately. The 84 at the other end came out of the calculation.

This example was never a survivor of the full finite search. The search first restricts the possible rows by lifting. The [companion theorem](METERS.md) proves that any fixed collection of moduli and any fixed number of leading and trailing digits can be fooled together, at arbitrarily late rows and at every positive allowance. The exponent used in all these tests is the actual leading index of the count.

## Unresolved

There is no new example of a later hit here. The proof leaves unbounded uniqueness open for these even allowances and does not settle uniqueness for all odd allowances. A branch may never host a real hit.
