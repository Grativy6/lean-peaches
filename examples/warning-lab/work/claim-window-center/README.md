# After halfway · A gap for every positive allowance

[Open the map](index.html) · [Read the argument](ARGUMENT.md) · [Lean proof](AfterHalfway.lean) · [Study map](MAP.md)

Let the sender identify any subset of up to k changed runs in an ordered list of n runs. All larger subsets share one distinct overflow answer. Both messages have fixed width. A hit means adding that warning costs one bit.

**For every positive allowance, the only hit through 3(k + 1) runs is the halfway hit at 2k + 1.** A later hit is at least k + 3 runs farther along. The constant 3 in this distance cannot be increased uniformly, since at k = 1 the first two hits are 3 and 7.

```lean
theorem after_halfway (k n : ℕ) (pos : 0 < k) (hit : Extra n k) :
    n = 2*k+1 ∨ 3*(k+1) < n

theorem band_iff (k n : ℕ) (pos : 0 < k) (hi : n ≤ 3*(k+1)) :
    Extra n k ↔ n = 2*k+1
```

The corresponding [Mathlib binomial statement](AfterHalfway.lean) includes saturated rows too. In this region the count is a power of two exactly when n ≤ k or n = 2k + 1. In the first case there is no possible overflow.

## Try it

1. At sixteen swaps, go from the first hit at 33 runs to the last excluded row at 51. The earliest unexcluded row under this theorem is 52. The direct count shows 52 is not a hit.
2. Try one swap at seven runs. The next hit appears exactly at the first row outside the gap.
3. Choose two swaps at 90 runs or click the orange point for three at 23. These are real later hits far outside the guaranteed gap.

The offline map directly computes 3,000 cases. The theorem covers every positive integer k with no imposed upper bound. The smaller cases in the proof are checked by exact arithmetic. The large cases use an inequality on the middle of a row of Pascal's triangle.

## Use the result

For any positive k, a search for a second hit can start at 3k + 4. The [new_start](Sharp.lean) theorem makes this precise. A search beyond that point may benefit from stronger bounds for particular allowances.

The theorem does not predict that every allowance has a second hit. For k = 0 every positive run count is a hit, so the positive-allowance hypothesis is essential. The broader classification remains open.
