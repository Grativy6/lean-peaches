# The price of a block

[Name a start](index.html) · [Compare bounds](index.html#bound) · [Proof in words](ARGUMENT.md) · [Lean map and replay](MAP.md)

## About this study

23 December 2026 · Christopher D. Pang with Hearthline. The example with 17 rows and tolerance 1/42 is deliberate. The denominator 42 in the exponent came from the estimates below.

## What can fit in five bits?

Pick the middle dot. It stands for position **84,966**. Move down one row. It now stands for **84,967**. With the plan known, both send exactly the same word, `01000`. It means slot eight. Each reader already knows the row.

Lose the plan and that word has 17 possible readings. There are 289 possible starts in all. Eight bits provide only 256 names. Nine suffice. Sending two separate five-bit labels wastes one bit.

This example comes from the proof. We needed to know how many times a block of length q could recur. The same approximation can hold at many consecutive starting positions. A disjoint plan can only use a few of them. For an inclusive interval from l through r and q positive, the exact worst-case number of labels is

| What the reader has | Labels required | Here |
| --- | ---: | ---: |
| The chosen disjoint plan | ⌊(r − l)/q⌋ + 1 | 17 |
| Only the interval and the block rule | r − l + 1 | 289 |

The first price allows the decoder to use the plan. The bits count the name of one start. An observer who receives the plan as part of the message has to account for it separately.

## What that buys the warning proof

Of n labeled runs, any subset of at most k may be swapped. Each allowed subset needs a distinct fixed-width name. If larger subsets exist, give all of them one shared warning. The warning costs a bit exactly when n > k and the number of legal subsets is a power of two.

For k positive the first hit is always n = 2k + 1. Any **other** hit must now satisfy

$$ k^{85} < (2^c n)^{42}. $$

| Sufficient hypothesis | c |
| --- | ---: |
| Every positive k | 53 |
| Also n ≥ 2^511 or k ≥ 2^279 | 24 |
| k ≥ 2^672 | 18 |

The exponent on k after taking a 42nd root is **2 + 1/42**. The earlier gain over two was 1/512. Grouping complete blocks is one part of that improvement. We also changed how the proof counts primes, repeated factors and neighboring factor pairs.

The direct window theorem gives more information near the thresholds. If k ≥ 2^(84(s + 8)), the only hit below 4^s k² is 2k + 1. The upper endpoint is excluded.

Choose s = 3. For every k ≥ 2^924 the result covers **all n through 17k²**, and even all n strictly below 64k². At the [first sufficient allowance for this test](k17.bin), the hit is 2^925 + 1. That allowance takes 925 bits or **116 bytes**, down from 11,265 bits or 1,409 bytes in the earlier sufficient condition. The old threshold for this test has 1 followed by 11,264 binary zeros. The new one needs 924 zeros.

No one enumerated this window. The proof deals with every n in it. The [binary file](k17.bin) contains only the allowance as an unsigned big-endian integer. Its predecessor takes the same byte count.

## Unresolved

These are sufficient bounds. The threshold need not be smallest. Small allowances really can hit again, including (k,n) = (1,7), (2,90) and (3,23). A lower bound on the location of a second hit still leaves infinitely many later rows. In particular this result leaves the sixteen-swap classification open.
