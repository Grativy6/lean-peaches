# One digit later

[Open the offline experiment](index.html) · [Argument](ARGUMENT.md) · [Proof and replay map](MAP.md)

## About this study

22 December 2026 · Hearthline for Chris Pang. Room A’s work on individual root addresses prompted this question. Can a short piece of the square fit tell us which row address survived?

## Try 20 swaps

The two displayed rows are 24,954,852,999,181 and 19,924,953,071,636. Each legal count is divisible by 2⁴⁰. Neither is a power of two. Look at the six digits shown first. Both rows give 61, yet one row is odd and the other is even. Read the seventh digit. Now one shows 61 and the other 125.

That one step changes the worst-case guarantee from zero to **39 low row bits**. Here the listener knows which count check was passed. The seven digits are taken after a fixed suffix of the fitted polynomial. They do not contain 39 independent bits of information.

## What Lean established

Let S be the number of legal subsets of n labeled runs at swap allowance k. Retain only the fact that 2ᵈ divides S. Take L consecutive digits of the square fit, starting immediately above its common low ending. The table gives exact worst-case guarantees. The lower-bound examples can be taken beyond any proposed starting row.

| k | Count condition | L | Number of low row bits determined |
| ---: | ---: | --- | --- |
| 16 | d ≥ 7 | 0–5 / 6–7 / 8 or more | 0 / 1 / max(L + 3, d + 4) |
| 18 | d ≥ 11 | 0–4 / 5–7 / 8 or more | L / 7 / max(L, d − 2) |
| 20 | d ≥ 6 | 0–6 / 7 or more | 0 / max(L + 1, d − 1) |

The legal count of a real hit must pass at least d = 2k. With that depth the first full readings at 16, 18 and 20 recover 36, 34 and 39 row bits respectively. Only 16, 18 and 20 full readings are attainable under those divisibility promises, for minimum storage costs of four, five and five bits.

[One question with two prices](SharpLimits.lean) gives a stricter comparison of the two input resources. At 16 swaps full recovery of L + 3 bits needs both d ≥ 7 and L ≥ 8. At 20 swaps recovery of L + 1 bits needs both d ≥ 6 and L ≥ 7. No amount of one compensates for falling below the other minimum.

For every allowance twice an odd number there is also a general [unfiltered decoding theorem](OddAddress.lean). Each retained digit recovers exactly one low row bit. That statement needs no divisibility promise.

## The actual warning

A hit requires n > k and S = 2ᵇ. The halfway hit n = 2k + 1 is known. For any other hit at 16, 18 or 20, the short reading can be taken directly from a square root computed from b. The [executable decoder](FullReturn.lean) recovers the only candidate given b and the [shorter calculation](FastDepth.lean) uses a smaller divisibility depth. Test the candidate’s actual count afterward.

Two later hits with the same short reading must be separated by at least 16 times the earlier count at 16 swaps, one quarter of that count at 18 and half at 20. This compares rows even across different exponent parities.

## Unresolved

Divisibility by a fixed power of two does not prove a hit. The exact information lower bounds are for all rows passing that divisibility condition. They need not be sharp on the subset of actual hits. The unbounded uniqueness questions remain open.
