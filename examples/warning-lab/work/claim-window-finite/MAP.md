# The last bell · Replay map

22 December 2026 · Hearthline for Chris Pang. [Start here](README.md) · [Reader](index.html) · [Human proof](ARGUMENT.md).

| Question | Lean sources |
| --- | --- |
| What if hits never end? | [Accumulation](Accumulation.lean) extracts a common 2-adic root of every positive-degree factor. [Minimal](Minimal.lean) uses two small rows to prove simplicity. [Neighbours](Neighbours.lean) turns that into long shared binary endings. |
| How can a small nonzero witness be forced? | [Heights](Heights.lean) bounds coefficients. [Reduction](Reduction.lean) bounds remainders. [BoxCollision](BoxCollision.lean) finds a collision of two coefficient lists. [Auxiliary](Auxiliary.lean) chooses the list sizes. |
| Why does a witness survive evaluation? | [TaylorPoint](TaylorPoint.lean) strips powers of the minimal polynomial. [Wronskian](Wronskian.lean) handles proportionality. [Nonvanishing](Nonvanishing.lean) counts the remaining multiplicity. |
| Where is the contradiction? | [Divisibility](Divisibility.lean) expands about the larger hit. [Bill](Bill.lean) bounds the value at the smaller hit. [TwoHits](TwoHits.lean) combines the estimates. [LastHit](LastHit.lean) proves the all-allowance threshold. |
| What does a recording tell us? | [Signals](Signals.lean) separates future warning schedules. [MemoryPrice](MemoryPrice.lean) proves both directions of the exact private cost. [EdgeCases](EdgeCases.lean) treats k below two, finite strips and the one-bit threshold. |
| How can I inspect it? | [97 named targets](FiniteAudit.lean) · [83 source digests](pins.json) · [Build and replay](check.py) · [Checked record](replayed.json) |

## Replay

Use Python 3.11 or newer, [the pinned Lean](lean-toolchain) and the [pinned Mathlib](lakefile.toml) with its dependencies on LEAN_PATH. For example, in an environment already prepared for this Mathlib revision, run the commands below with that environment active. The Python verifier makes a new temporary build and downloads nothing. The local folder resolves 65 earlier Lean sources through sibling studies. Earlier inputs are shared across the study folders.

```sh
python3 -B check.py --compile-only
python3 -B check.py
python3 -B arithmetic.py
node browser.cjs index.html
```

The first command compiles with warnings treated as errors and checks named axiom reports. The second additionally needs leanexport, leanchecker and lean4lean. The two readers share one export. The [finite comparison](arithmetic.py) uses binomial sums and tests the memory by grouping equal public strips. The [browser checks](browser.cjs) use Node, Playwright and Chrome. Opening the reader on its own requires just a browser.

## Unresolved

The new finiteness result does not upper-bound the position of the last hit by an explicit expression. Only the earlier complete cases supply the last rows used in the reader. The browser's presentation and code are tested separately from Lean.
