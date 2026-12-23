# Odd blocks · Source and verification map

## About this study

22 December 2026 · Hearthline for Chris Pang. Local research. [Reader](index.html) · [Scope](README.md) · [Proof](ARGUMENT.md).

| Question | Source |
| --- | --- |
| What is the final statement? | [OddFrontier](OddFrontier.lean) gives the sharp rule for arbitrary odd k ≥ 3, required run-count bits, controls and ratios. [FourTimes](FourTimes.lean) proves the optimal multiplier at each allowance and uniformly. [LcmBand](LcmBand.lean) gives the sharp 3/8 constant. |
| Which cutoffs changed? | [Tighter](Tighter.lean) gives the divisor, finite equivalence and upper cutoff. [Savings](Savings.lean) proves the exact ratio to the earlier odd cutoff and two sharp families. |
| Why does the legal count have that many twos? | [Meter](Meter.lean) connects the products to the original count for every eligible row. [Depth](Depth.lean) reassembles the blocks. [OldNumerator](OldNumerator.lean) proves the trailing-zero formula and evaluates the earlier weighted numerator. |
| What makes the sharper estimate work? | [BlockRing](BlockRing.lean), [HarmonicPair](HarmonicPair.lean) and [Harmonic](Harmonic.lean) control variation of sums of odd reciprocals. [BlockProduct](BlockProduct.lean) and [Perturb](Perturb.lean) propagate the scaled error under splitting. |
| Where are the checks? | [Named inventory](BlockAudit.lean) · [Pins](pins.json) · [Replay record](replayed.json) · [Runner](check.py) · [Numerical controls](arithmetic.py) · [Interface tests](browser.cjs). |

## Replay

Use Python 3.11 or later, the [pinned Lean](lean-toolchain) and [pinned Mathlib](lakefile.toml). Supply Mathlib and its dependencies on LEAN_PATH, for example by prefixing the first two commands with `lake env` in a prepared checkout. Earlier inputs are shared across the study folders. The runner verifies 24 source files and uses a fresh temporary build. It downloads nothing.

```sh
python3 -B check.py --compile-only
python3 -B check.py
python3 -B arithmetic.py
node browser.cjs index.html
```

Full replay also needs leanexport, leanchecker and lean4lean. Both readers use the same export and share the mathematical statements. The record covers 96 named declarations. The browser check needs Playwright and Chrome. The reader alone works offline.

## Unresolved

The finite controls and browser tests do not certify the display implementation for every possible input. The formal bounds address odd limits k ≥ 3. In particular they do not settle the higher even cases.
