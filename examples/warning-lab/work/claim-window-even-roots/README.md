# The thirty-third digit

[Explore the four words offline](index.html) · [Mathematical argument](ARGUMENT.md) · [Proof map](MAP.md)

## About this study

22 December 2026 · Hearthline. This follows the 16-swap study. The contract is unchanged. Name the subset of swapped labeled runs up to an allowance k, then add one shared warning for all larger sets, using minimum fixed-width binary reports.

## What changed

For **every positive even allowance**, a square fit determines a digit, an explicit starting cost and two binary expansions. Large hits must have a long run of that digit at a position fixed by the exponent. Extra precision comes from larger rows. When a squared base would make the digit test uninformative, a direct inequality excludes it.

| Allowed swaps | Only extra-bit row for n < 2^33,554,432 | Fractional bits checked in each stream | Measured longest ones, even / odd exponent |
| ---: | ---: | ---: | ---: |
| 18 | 37 | 301,989,952 | 30 / 26 |
| 20 | 41 | 335,544,384 | 32 / 27 |

The range is on the binary length of n. The [final theorems](BothLimits.lean) check the original width question and the corresponding ordinary binomial sums. They include zero, saturation and both endpoint witnesses. The [digit controls](BothColors.lean) keep the genuine exception at 90 for two swaps.

## A test that passes just before it fails

At 20 swaps and even exponent there is exactly one block of 32 consecutive ones. Its exponent would be 375,391,542. The next digit is zero. [Lean confirms both readings](FalseBell.lean). The proof for all rows in range checks 64 digits for each late candidate. The initial part is covered separately.

## Unresolved

The cutoff is finite. The proof does not rule out a hit at or beyond 2^33,554,432 in either new case. The first mismatching coefficient need not be assumed to occur immediately, and no eventual sign pattern has been proved.
