# A power beyond the square

[Compare the thresholds](index.html) · [Try five intervals](index.html#pool) · [Watch rounding errors](index.html#grid) · [Mathematical argument](ARGUMENT.md) · [Lean map](MAP.md)

## About this study

23 December 2026 · Christopher D. Pang with Hearthline. The earlier proof cleared any fixed multiple of k² once k was sufficiently large. This chapter proves a power strictly above two and brings the sufficient input for seventeen squares down to [1,409 bytes](k17.bin).

## The question

Each of n labeled runs can be changed or unchanged. Up to k changes, the fixed-width report names the exact subset. All larger subsets share one extra answer, provided such a subset exists.

Call a row a **hit** when adding this answer costs an extra bit. The number of allowed subsets is Sₖ(n) = Σ choose(n,j) for j from 0 to k. A hit occurs exactly when n > k and Sₖ(n) is a power of two.

The first hit for every positive k occurs at n = 2k + 1. Pair each subset with its complement. Exactly one member is allowed, so the legal count is 2^(2k). How far out must a second hit lie?

## The new result

For **every positive k**, any later hit must satisfy

$$ k^{1025} < (2^{62} n)^{512}. $$

When k ≥ 2⁸¹⁹² the stronger conclusion is

$$ n > k^{2+1/512}/2^{18}. $$

The [Lean theorem](PowerLaw.lean) uses only integer powers for this comparison. For k ≥ 2²⁷⁹ or n ≥ 2⁵¹¹ the exponent 62 in the first inequality may be replaced by 24. The earlier linear and quadratic exclusions still apply, and are often stronger at smaller sizes.

A second result makes the power law easier to use. If the binary representation of k has at least 1,024(s + 8) + 1 digits, then every later hit has **n ≥ 4ˢ k²**. Equality at this lower endpoint is left open by that particular test.

| Chosen multiple t | Sufficient bit length of k | A second hit would require |
| ---: | ---: | ---: |
| 1 to 3 | 9,217 | n ≥ 4k² |
| 4 to 15 | 10,241 | n ≥ 16k² |
| **16 to 63** | **11,265** | **n ≥ 64k²** |
| 64 to 255 | 12,289 | n ≥ 256k² |

For any such k, the only hit through t k² is 2k + 1. The bounds say how much suffices. The smallest working thresholds are unknown.

## Open the seventeen example

At k = 2¹¹²⁶⁴ Lean checks **every n ≤ 17k²**, including the endpoint. The unique hit is 2¹¹²⁶⁵ + 1. The [sample file](k17.bin) is the exact unsigned integer k, written most significant byte first. Its first byte is 01, followed by 1,408 zero bytes. The browser can reproduce it. The earlier sufficient bit length of k was 2²⁶⁵⁴, a 799-digit decimal number. Today the actual k fits in a small file.

Click **One below**. Subtracting one turns every remaining bit to one, and the file loses a byte. The preceding step still rules out a later hit below 16k². That guarantee alone falls short of the requested 17k². The unanswered region has no implied winner.

## What paid for it?

The earlier proof bounded the number of primes in many short intervals. Each interval had a rounding allowance of its own. Here we add up the signed errors first. Reciprocal curves turn a long enough run of roundings into an almost evenly spaced set. Where a short repetition would interfere, we bound how often it can happen.

The proof also uses a stronger lower estimate for the prime sieve and charges the full contribution of a large prime only once. The final contradiction compares an upper price of 229/512 of the scale Lk with a required price greater than 232/512, where L is the bit length of n. The [argument](ARGUMENT.md) explains both sides.

## Unresolved

The width condition restricts k, the swap allowance. It does not make 17k² cases practical to enumerate. The proof reasons over the interval without enumerating it. Later hits do occur at small limits, including 7 runs at one swap, 90 at two and 23 at three. The new lower bound does not supply a final row for the unresolved even allowances, or classify all later hits.
