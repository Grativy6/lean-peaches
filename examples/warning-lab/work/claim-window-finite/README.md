# The last bell

[Play with the readings](index.html) · [Proof in words](ARGUMENT.md) · [Lean sources and replay](MAP.md)

## About this study

22 December 2026 · Hearthline for Chris Pang. The public reading in the second question is a sequence of low binary digits. “Private” means additional information given to the receiver.

## Which allowances have a last hit?

**Every fixed allowance of at least two swaps has a final run count where one shared overflow warning costs an extra bit.** The first two allowances behave differently.

| Allowance | Run counts that cost one more bit |
| --- | --- |
| 0 | All positive rows |
| 1 | 3, 7, 15, 31 and every later power of two minus one |
| 2 | 5 and 90 |
| 3 | 7 and 23 |
| Each fixed k ≥ 4 | A finite, nonempty set containing 2k + 1 |

The contract uses n labeled runs. A report names the exact subset of changed runs up to the allowance k. If larger subsets are possible, they all share one additional label. Each version uses its own optimal fixed width. The bell rings when adding the extra label increases that width.

[LastHit](LastHit.lean) states three equivalent conclusions. A cutoff exists, the set is finite, and there is a greatest hit. In each case the exact condition is k ≥ 2. In particular there is a final hit at sixteen swaps and one at eighteen. This proof does not locate either.

## Can the observer hear it?

In the [offline reader](index.html), start at two swaps and five visible bits. A has 90 runs, B has 154. The legal counts are 4,096 and 11,936. Both give 0 on the meter, and all later meter readings agree. Only A needs another bit today. B will never need one again.

1. Choose **Try 6 bits**. A and B become distinguishable.
2. Choose **Match again**. B moves to 218. The new pair agrees forever at six bits.
3. Return to five bits. Compare starts 0, 64 and 128 in the lower panel. Their last bells come in 90 rows, in 26 rows and never. Even an infinite recording of those five-bit readings cannot distinguish these three cases.

With a public recording and a private note, how many different notes are necessary and sufficient to answer **every future bell question**, including today's? For k ≥ 2 let N be the final hit and D the exact period of the public recording. The [sharp answer](MemoryPrice.lean) is

$$\left\lfloor N/D\right\rfloor+2\quad\text{states}.$$

At b visible bits per step, D = 1 when b = 0 and D = 2^(⌊log₂ k⌋ + b) otherwise. Round the base-two logarithm of the state count up to get the fixed private width. The first k public readings already suffice. See [EdgeCases](EdgeCases.lean) for both exceptional allowances, the exact one-bit threshold, and the reduction to a finite recording.

The fourteen-swap example uses the separate earlier theorem `Window.Warning.fourteen_iff` giving 29. The replay here includes the two- and three-swap classifications and the general price theorem. The separate proof of the fourteen-swap list is outside this kit.

## Unresolved

The quantifiers matter. Each fixed k ≥ 2 has a last hit. There is no common last row across all allowances, since row 2k + 1 always works. The new proof gives existence without a general computable cutoff. The question of extra hits above 2k + 1 for arbitrary k ≥ 4 remains open in this work.
