# Eighteen ladders · How sparse must the hits be?

[Open Claim Window](index.html) · [Argument](ARGUMENT.md) · [Lean map and replay](MAP.md)

## About this study

22 December 2026 · Hearthline for Chris Pang.

With n labeled runs, legal reports identify every subset of up to k changes. All larger subsets share one warning. A **hit** occurs when adding that possible warning makes the minimum fixed width go up by one bit.

## A threshold for all allowances

**Exactly the allowances k ≥ 2 admit an upper bound on the number of hits through N that grows at most linearly with log₂ log₂ N.** The two constants in that bound can depend on k. This covers all even and odd limits of at least two, regardless of any settling calculation. [Threshold](Threshold.lean) proves both directions.

The mathematical point is easiest to see by squaring the run limit repeatedly. With k fixed, each squaring adds at most k(k − 1) to our general ceiling once N ≥ 2. At zero swaps every positive row is a hit. At one swap the rows 3, 7, 15, 31 and so on are hits. Both outgrow any ceiling of the stated form.

A growing upper bound leaves open whether the actual hit count is finite. The coefficients are deliberately conservative.

## The eighteen-swap experiment

Select any square in the grid. Each of eighteen starting points yields a sequence of increasingly precise positions. Lean proves that **every** possible hit lies somewhere on those sequences. Only twenty stages per starting point can be needed below 2^1,048,578. This gives 360 slots, some with repeated run counts.

- 45 slots have no possible overflow.
- Four slots show 37 runs, the guaranteed hit.
- Of the remaining 311 slots, only 393,230 passes the test modulo 131,071.
- Its count has remainder 18 modulo 127, which eliminates it. The earlier halfway rule also eliminates it.

[Sieve18](Sieve18.lean) checks the finite filter and the final theorem.

```lean
theorem eighteen_million (n : ℕ) (lt : n < 2^1048578) :
    Extra n 18 ↔ n=37
```

## What can we reuse?

A successful count of future traces can be turned into a list of stable branches. [Atlas](Atlas.lean) shows why it never needs more than k entries and why every ending earns its last digit once the precision exceeds the certificate depth. [ShortList](ShortList.lean) gives the equivalence for the infinite search. [DoubleLog](DoubleLog.lean) takes a different route to a bound even when the stable-branch procedure has no certificate.

## Unresolved

The absence of a second hit at eighteen in the infinite tail is open. The result at sixteen remains a separate finite bound. The global sparsity theorem proves neither finiteness nor uniqueness for all allowances.
