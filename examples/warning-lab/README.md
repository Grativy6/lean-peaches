# The warning bit lab

**Workshop 50 · Christopher D. Pang with Hearthline · 23 December 2026**

[Open the offline lab](index.html) · [All studies](MAP.md) · [Replay instructions](REPLAY.md) · [Earlier results through nine swaps](../warning-bit/README.md)

You need to report exactly which of n labeled runs changed. Up to k of them may have changed. If more changed, one shared answer says **overflow**. When does adding that warning make every fixed-width report one bit longer?

Let S(n,k) be the sum of the first k + 1 binomial coefficients in row n. For n > k, the answer is exactly when S is a power of two. Call that a hit. At n = 2k + 1 every subset pairs with its complement and exactly half the subsets are allowed. That is always the first hit. **Can it happen again?**

## Three experiments to start with

1. **[Wait for reading 17](work/claim-window-exact-period/index.html).** Move one counter a row ahead. Sixteen replies agree in binary. Ask once more. The proof gives the exact period for every modulus and shows why k consecutive readings always suffice.
2. **[Uncover the eighth meter](work/claim-window-finite-bases/index.html).** Keep the first seven meters and increase the precision. One digit in a new base rules out every row. For any fixed finite panel and k ≥ 2, some impossible target powers can pass at every depth when the row is allowed to vary coherently.
3. **[Back to 138](work/room-a-stripes/again.html).** A pair separates at depth nine and the same address loses two places at depth 72. The [all-depth result](work/room-a-stripes/AGAIN.md) concerns one binary address. It does not give every loss in the tree.

## Where does a check stop helping?

* [The seventeenth test](work/claim-window-prefix/index.html). A wrong 4,201-bit count has the right length, agrees at both ends and passes sixteen prime checks. Ask the prime 83.
* [Three paths to no](work/claim-window-three-turns/index.html#pair). Keep the row fixed at 11,505,874. Two tests can pass if they use different exponents. Link them and see why a shared label cannot make the checks agree.
* [The seventeenth block](work/claim-window-many-blocks/index.html). A prediction fails at 137 swaps. The separate [proof](work/claim-window-many-blocks/All137.lean) still leaves exactly one hit, at 275 runs.
* [What the first 83 bits missed](work/room-a-stripes/seventeen.html). Two starts agree on every inspected digit. Only one starts a full stretch of 44 allowances. The first loss on the other is at offset 17.

## What is settled?

| Allowance | Run counts or bounds | Where to look |
| --- | --- | --- |
| 0 | Every positive n | [First chapter](../warning-bit/README.md) |
| 1 | 2ᵇ − 1 for b ≥ 2 | [First chapter](../warning-bit/README.md) |
| 2 | 5 and 90 | [Two changes](../warning-bit/core/Warnings.lean) |
| 3 | 7 and 23 | [Three changes](../warning-bit/core/Warnings.lean) |
| 4 through 15 | Only 2k + 1 | [Through nine](../warning-bit/README.md), [10](work/claim-window-ten/README.md), [11](work/claim-window-eleven/README.md), [12](work/claim-window-twelve/README.md), [13 and other odds](work/claim-window-thirteen/README.md), [14](work/claim-window-fourteen/README.md) |
| Odd 17 through 137 | Only 2k + 1 | [Through 63](work/claim-window-shorter/Through64.lean) · [Through 137](work/claim-window-many-blocks/Through137.lean) |
| Even 16 through 64 | Only 2k + 1 below 2³²⁷⁷⁰. At most k + 1 total, strengthened to 45 at k = 46 | [One per root](work/claim-window-shorter/README.md) |
| Every fixed k ≥ 2 | A finite, nonempty set with a last hit | [The last bell](work/claim-window-finite/README.md) |

At [sixteen swaps](work/claim-window-prefix/README.md), 33 runs works. Any later hit needs at least **4850450862254548893366439870992735415465548303 bits** just to write the number of runs in binary. [Inspect the bound](work/claim-window-prefix/RunBound.lean) and the [earlier calculation](work/claim-window-tilt/README.md). A finite bound on the number of hits does not locate every hit. The [odd stopping rule](work/claim-window-odd-blocks/README.md) gives an effective finite search for each fixed odd allowance of at least three.

## Reading the evidence

The [study map](MAP.md) connects the observation questions to the actual-hit arguments. [Room A](work/room-a-stripes/README.md) investigates binary roots. [From roots to hits](work/claim-window-crossover/README.md) shows how a deficit of roots can reduce an upper bound. Losing two roots does not exhibit or eliminate two particular natural-number hits.

The [lab](index.html) includes 81 interactive experiments and two additional text routes. The [stripe census](work/room-a-stripes/CENSUS.md) proves the root counts for allowances 2 through 2,048. The [latest test](work/room-a-stripes/SEVENTEEN.md) reaches LaneAudit. The proofs, records, finite calculations and interactive illustrations serve different purposes. [How to check them](REPLAY.md).

## Unresolved

The complete classification of even allowances from 16 upward and a uniform uniqueness theorem for odd k ≥ 5 remain open. The proposed stripe arguments are labeled separately. No new claim about the repository’s Riemann hypothesis reconstruction is made here.
