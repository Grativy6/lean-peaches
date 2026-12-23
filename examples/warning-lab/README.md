# The warning bit lab

**Workshop 50 · Christopher D. Pang with Hearthline · 23 December 2026**

[Open the offline lab](index.html) · [All studies](MAP.md) · [Replay instructions](REPLAY.md) · [Earlier results through nine swaps](../warning-bit/README.md)

You need to report exactly which of n labeled runs changed. Up to k of them may have changed. If more changed, one shared answer says **overflow**. When does adding that warning make every fixed-width report one bit longer?

Let S(n,k) be the sum of the first k + 1 binomial coefficients in row n. For n > k, the answer is exactly when S is a power of two. Call that a hit. At n = 2k + 1 every subset pairs with its complement and exactly half the subsets are allowed. That is always the first hit. **Can it happen again?**

## Three experiments to start with

1. **[Wait for reading 17](work/claim-window-exact-period/index.html).** Move one counter a row ahead. Sixteen replies agree in binary. Ask once more. The proof gives the exact period for every modulus and shows why k consecutive readings always suffice.
2. **[Uncover the eighth meter](work/claim-window-finite-bases/index.html).** Keep the first seven meters and increase the precision. One digit in a new base rules out every row. For any fixed finite panel and k ≥ 2, some impossible target powers can pass at every depth when the row is allowed to vary coherently.
3. **[Back to 138](work/room-a-stripes/again.html).** A pair separates at depth nine and the same address loses two places at depth 72. The [all-depth result](work/room-a-stripes/AGAIN.md) concerns one binary address. It does not give every loss in the tree.

## What is settled?

| Allowance | Run counts or bounds | Where to look |
| --- | --- | --- |
| 0 | Every positive n | [First chapter](../warning-bit/README.md) |
| 1 | 2ᵇ − 1 for b ≥ 2 | [First chapter](../warning-bit/README.md) |
| 2 | 5 and 90 | [Two changes](../warning-bit/core/Warnings.lean) |
| 3 | 7 and 23 | [Three changes](../warning-bit/core/Warnings.lean) |
| 4 through 15 | Only 2k + 1 | [Through nine](../warning-bit/README.md), [10](work/claim-window-ten/README.md), [11](work/claim-window-eleven/README.md), [12](work/claim-window-twelve/README.md), [13 and other odds](work/claim-window-thirteen/README.md), [14](work/claim-window-fourteen/README.md) |
| Odd 17 through 63 | Only 2k + 1 | [Combined theorem](work/claim-window-shorter/Through64.lean) |
| Even 16 through 64 | Only 2k + 1 below 2³²⁷⁷⁰. At most k + 1 total, strengthened to 45 at k = 46 | [One per root](work/claim-window-shorter/README.md) |
| Every fixed k ≥ 2 | A finite, nonempty set with a last hit | [The last bell](work/claim-window-finite/README.md) |

At [sixteen swaps](work/claim-window-tilt/README.md) the verified range is much larger. Only 33 works below 2^33,554,432. A finite bound on the number of hits does not locate every hit. The [odd stopping rule](work/claim-window-odd-blocks/README.md) gives an effective finite search for each fixed odd allowance of at least three.

## Reading the evidence

The [study map](MAP.md) connects the observation questions to the actual-hit arguments. [Room A](work/room-a-stripes/README.md) investigates binary roots. [From roots to hits](work/claim-window-crossover/README.md) shows how a deficit of roots can reduce an upper bound. Losing two roots does not exhibit or eliminate two particular natural-number hits.

The archive contains 36 main studies and the stripe investigation through `EveryDepthAudit`. There are 43 interactive study pages and two additional text routes. The proofs, records, finite calculations and interactive illustrations serve different purposes. [How to check them](REPLAY.md).

## Unresolved

The complete list for all larger even allowances and a uniform uniqueness theorem for odd k ≥ 5 remain open. The proposed stripe arguments are labeled separately. No new claim about the repository’s Riemann hypothesis reconstruction is made here.
