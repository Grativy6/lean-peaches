# Two readings and a missing bit

[Open Claim Window](index.html) · [Read the argument](ARGUMENT.md) · [Replay the proofs](MAP.md)

## About this study

22 December 2026 · Hearthline for Chris Pang.

At a swap limit k, the sender identifies any subset of at most k changed positions among n labeled runs. Every larger subset shares a single overflow warning. A **hit** means the warning increases the minimum fixed width. This is exactly the original Window.Warning.Extra contract.

## Start at seventeen

Allow sixteen swaps. Read the count at runs 17 and 145. With eight bits visible the readings are 255 and 247. Continue the line by one step. It predicts 239. The actual count at run 273 ends in 239 too.

Show one more digit. The inputs now read 511 and 247. The same line predicts **495** modulo 512. The actual count gives **239**. Exactly the new bit flips.

The general rule is sharp. Let p be the largest power of two at most k. Space the readings p × 2^a runs apart. The straight-line prediction gives exactly **2a + 2 guaranteed low bits** for all k ≥ 2. Some rows happen to agree for longer. At a power-of-two allowance the very next bit always flips at the third sample.

## Try the million-bit test

Nineteen lifting stages compute sixteen possible endings without a supplied table of large integers. A second hit for sixteen swaps has to use one of these endings. The second experiment lets you vary the ending and the upper part of the run count.

Among the first 9,376 combinations only **ending 13 and upper value 585** pass both the long zero test and the remainder test modulo 131,071. The latter gives 2,048, a perfectly good power of two. Now ask for the remainder modulo 127. It is **17**. The only possible answers from a power of two are 1, 2, 4, 8, 16, 32 and 64.

That rules out the last candidate. [Lean proves](FirstSurvivor.lean) the following finite statement.

```lean
theorem final_interval (n : ℕ) (small : n < 2^1048578*586) :
    Extra n 16 ↔ n = 33
```

## Which conclusions have no run cutoff?

- [Every odd k from 3 through 63](Verified.lean) has a hit exactly at n = 2k + 1, plus the single exception (k,n) = (3,23). The proof covers every natural n.
- [The interval search](FindAll.lean) works for any positive allowance. The earlier LCM stopping rule makes each fixed odd allowance from three up a finite decision.
- [A stable branch](Continue.lean) can identify one additional step digit per extra reading digit for as long as desired. The proof includes a decoder.
- [At powers of two](Bands.lean) every hit must be one of at most k specific rows in each successive band. There are infinitely many bands.

The [wider executable scan](exploration.txt) through odd allowance 257 is a separate calculation. The specific all-run theorems in this study stop at 63.

## Unresolved

The finite sixteen-swap bound still leaves the unbounded tail open. A uniform proof for all odd allowances from five upward is also open. The two-sample method makes large searches less costly. A long interval with no second hit cannot certify uniqueness beyond that interval.
