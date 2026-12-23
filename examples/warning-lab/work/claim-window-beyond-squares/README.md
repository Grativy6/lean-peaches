# Beyond every fixed multiple of k²

[Choose a multiplier](index.html) · [Find the starting pair](index.html#motion) · [Weigh the primes](index.html#sieve) · [Mathematical argument](ARGUMENT.md) · [Proof map](MAP.md)

## About this study

23 December 2026 · Christopher D. Pang with Hearthline. The earlier bound excluded another hit through a fixed fraction of k². We can now choose **any fixed multiple of k²** if we allow a sufficiently large starting k.

## The original question

There are n labeled runs. Up to k may have changed. The report has to identify the exact changed subset, with a fixed number of bits per message. Add one answer for all violations when more than k changes are possible. A **hit** means that this shared overflow warning increases the minimum width.

There are Sₖ(n) = Σ choose(n,j) legal reports for j from 0 through k. A hit occurs exactly when n > k and Sₖ(n) is a power of two. The first hit is at n = 2k + 1. Complementing a subset shows that the legal reports fill exactly half the row there.

## What Lean proved

**For each fixed natural t, there is a threshold after which the only possible hit through t k² runs is 2k + 1.** Both even and odd allowances are included. Equivalently, there are only finitely many exceptional pairs (k, n) with n ≤ t k².

If later hits occur for successively larger allowances, their ratio n/k² must eventually exceed every fixed number. This is a statement about what any such sequence would have to do. Its existence remains open.

There is also a single integer inequality for every positive allowance. Write L = ⌊log₂ n⌋ + 1 for the number of binary digits in the run count. Every later hit satisfies

$$ k^{242} L < (2^{47} n)^{121}.$$

The constant 47 drops to 24 at L ≥ 512 and to 18 at L ≥ 2¹⁹²⁸. This last inequality says the ratio n/k² must exceed the 121st root of L divided by 2¹⁸. The root grows very slowly.

## Why the threshold matters

| Chosen t | Level s | Sufficient bit length of k | Required n/k² at any later hit |
| ---: | ---: | ---: | ---: |
| 1–3 | 1 | 2²¹⁷⁰ | At least 4 |
| 4–15 | 2 | 2²⁴¹² | At least 16 |
| **16–63** | **3** | **2²⁶⁵⁴** | **At least 64** |
| 64–255 | 4 | 2²⁸⁹⁶ | At least 256 |

At t = 17 the sufficient **bit length** of k is itself a 799-digit decimal integer. It would be impractical to enumerate the remaining rectangle. The bound does prove an exact finite reduction for each fixed multiplier. We have no claim of an optimal threshold here.

Small allowances do have exceptions. At three swaps, 23 runs is a later hit inside 3k². At two swaps, 90 is a later hit. One swap admits all rows one less than a power of two from three onward. The finite reduction keeps these cases.

## What paid for the improvement?

The outer binomial coefficient must be big. At a hit, every prime above k dividing it must agree with the same proposed exponent. The earlier proof paid for a full interval of possible primes and a full row of possible factor pairs. Two arguments lower those costs.

- **Factor pairs.** A move one place right and four down can start at (21, 96), (22, 92) or (23, 88) in a band of 17 products. Its product change is +8, 0 or −8. That extra reading identifies the start. Lean proves why the same principle works in general.
- **Prime intervals.** Assign a squared weight to every number. A prime above the cutoff earns one. Composites can earn weight too. The sum nevertheless bounds the prime count. The proof controls that total without testing every number in a potentially enormous interval.

The examples in the [reader](index.html) are finite. The thresholds and the all-row inequality come from the Lean proof.

## Unresolved

The result excludes an expanding initial region. It supplies no upper stopping rule for a fixed unresolved even allowance such as 16. A uniform classification for every k and n is still open.
