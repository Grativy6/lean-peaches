# Fourteen swaps · Only twenty-nine

[Open Claim Window](index.html) · [Argument](ARGUMENT.md) · [Lean theorem](FourteenSwaps.lean) · [Source map](MAP.md)

**A fixed-width warning costs another bit at fourteen swaps exactly when there are 29 labeled runs.** This covers every natural run count. The unbounded part uses a quadratic factor beside twelve separate roots.

```lean
theorem fourteen_iff (n : ℕ) : Extra n 14 ↔ n = 29

theorem fourteen_power_cases (n : ℕ) :
    (∃ b : ℕ, (∑ i ∈ Finset.range 15, n.choose i) = 2^b) ↔ n ≤ 14 ∨ n = 29
```

The sender and receiver agree on the order of the runs. Each run either preserves its middle two writes or swaps them. The sender must identify exactly which runs changed whenever at most fourteen did. All larger subsets share one overflow answer. No extra information accompanies the fixed-width message.

If there are fourteen or fewer runs, every subset is legal. At 29 runs each subset pairs with its complement. Exactly one side has at most fourteen members. The legal answers fill 2²⁸ = 268,435,456 labels. One more answer raises the minimum from 28 bits to 29. [The price and sender](Threshold14.lean) hold for this whole model.

## Three things to try

1. **Flip all 29** in [the message](index.html). Choose any subset and flip it. Exactly one side needs the warning. The sender's zero-based overflow label is 268,435,456.
2. Try [the leftover](index.html#empty). At 30 runs and fourteen swaps, multiplying the legal count by 840 leaves remainder 3 modulo 31. Subtract the single empty subset before multiplying. The remainder becomes zero. Switch to thirteen to see why the correction changes with parity.
3. In [the last case](index.html#depth), show 20 low bits, then 22, then 23. A number in the proof called the pivot must be distinguishable from zero. At 22 bits the sole surviving pair of remainders is **29 / 29**. Bit 23 exposes 4,194,304.

## Two distinct results

The [constant-remainder theorem](EvenResidue.lean) classifies the correction for every swap limit, even after discarding an arbitrary finite prefix. The old odd rule groups sizes starting with 0 and 1. The even rule groups 1 and 2, leaving size 0 alone. The least positive multiplier at fourteen is 840. This gives a necessary condition that still depends on the exponent.

The [unbounded proof](Exclusion14.lean) uses an additional argument. A second hit would imply that two different exponent lists produce identical observations. The same observations would recover all the exponents. That contradiction closes the range above [the first threshold](Reach14.lean). The combined classification uses no assumed cutoff.

## Replay

Use Python 3.11 or newer and [Lean 4.37.0-rc1](lean-toolchain). The four commands below require no Mathlib. The labels are 8,250 distinct test cases. The browser comparison is finite.

```sh
python3 -B check_residue.py
python3 -B labels.py
python3 -B arithmetic.py
python3 -B build.py
node browser.cjs index.html
```

The build command checks the supplied data and the HTML byte for byte with Python alone. The browser test uses Node, Playwright and Chrome. The first command and both full proof replays need leanexport, leanchecker and lean4lean on PATH. They accept `--compile-only` to skip the exported proof checks.

With [the pinned Mathlib](lakefile.toml) and its dependencies on LEAN_PATH, run the following from this directory. The first command is a lighter replay of the earlier bounded result. The second is the complete fourteen-swap proof. In a prepared Lake checkout, prefix each with `lake env`.

```sh
python3 -B check_threshold.py
python3 -B check.py
```

The full replay checks 42 source files in a fresh temporary directory and exports about 394 MB. The local run took about eight minutes and peaked near 4.9 GiB. The computation that discovered the algebraic witnesses is unnecessary for checking the proof. The two proof readers share their input and formal statements. Earlier and later inventories overlap.
