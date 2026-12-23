# Move one bit · Source and replay map

## About this study

22 December 2026 · Main-room Hearthline for Chris Pang. [Guide](README.md) · [Human argument](ARGUMENT.md) · [Experiment](index.html).

## Main statements

| What to check | Lean route |
| --- | --- |
| A rate of one digit per k steps and the exact obstruction above it | [SharedBudget](SharedBudget.lean) defines Covers and Always. [CompleteRate](CompleteRate.lean) supplies the finite criterion for odd moduli. [AnyModulus](AnyModulus.lean) handles any positive integer modulus. |
| How to construct the imitation | [OddCycle](OddCycle.lean), [TwoIntervals](TwoIntervals.lean), [MovingWindow](MovingWindow.lean) |
| Sharp threshold at k = 1, and a false row from a true hit | [ExactOne](ExactOne.lean) and [OneStepAway](OneStepAway.lean) |
| Why the high readings synchronize the two row centers | [CenterWindow](CenterWindow.lean), [Fourth](Fourth.lean), [LockedCenter](LockedCenter.lean), [LowGuard](LowGuard.lean) |
| Which odd tests rule out a target at 24 swaps | [Joint](Joint.lean), [TwentyNine](TwentyNine.lean) and [NextExponent](NextExponent.lean) |
| Exact three budgets and all 17 gaps | [Boundary A](BoundaryA.lean), [Boundary B](BoundaryB.lean), [Boundary C](BoundaryC.lean) and [SplitTotals](SplitTotals.lean) |
| Why the supplied modular lists suffice | [RemainderList](RemainderList.lean), [Packed](Packed.lean), [AllResidues](AllResidues.lean), [Catalog](Catalog.lean) and [OddTables](OddTables.lean) |
| Large modulus witnesses for residues 1 and 2 | [8,191 · 1](Odd8191x1.lean), [8,191 · 2](Odd8191x2.lean), [131,071 · 1](Odd131071x1.lean), [131,071 · 2](Odd131071x2.lean), [524,287 · 1](Odd524287x1.lean), [524,287 · 2](Odd524287x2.lean) |
| Which input endings survive each binary test | [LowList](LowList.lean), [LowNumbers](LowNumbers.lean), [DeepEndings](DeepEndings.lean) |
| Inspect all splits one digit above the boundary | [LastSplits](LastSplits.lean), [BySplit](BySplit.lean), [CheckSplits](CheckSplits.lean), [A](LastA.lean), [B](LastB.lean) and [C](LastC.lean) |

## Replay

[Source pins](pins.json) · [Lean version](lean-toolchain) · [Mathlib revision](lakefile.toml) · [Check driver](check.py) · [Inventory](GrowthAudit.lean) · [Record](replayed.json).

This study reuses 25 earlier Lean files. Earlier inputs are shared across the study folders. The runner finds them in adjacent studies. The previous definition of Echo is in LeadingDigits.lean. The earlier change estimate is in SmallSteps.lean. The centering results come from the earlier study of 16 swaps.

Use Python 3.11 or newer, Lean and Mathlib as pinned, and leanexport, leanchecker and lean4lean on the path in a matching environment. The proof driver builds in a fresh directory. It downloads nothing. Allow several GiB of memory. Both readers consume one common export.

```sh
lake env python3 -B check.py --compile-only
lake env python3 -B check.py
python3 -B survey.py
python3 -B render.py
node browser.cjs
```

[Controls](controls.sh) require a fresh TESTDIR with the compiled modules on LEAN_PATH. [Arithmetic survey](survey.py) independently enumerates the possible residues at each modulus, regenerates and compares all proposed Lean certificate data, and checks the [display table](cells.json). It uses the Python standard library. [Page assembler](render.py) · [Page source](reader.in) · [Offline browser tests](browser.cjs) with Node, Playwright and Chrome.

## Unresolved

The proofs establish the rate, modular restriction and exact existence or impossibility statements. The browser recomputes the example counts. Its presentation of the nearest row for a positive split uses the arithmetic survey. The Lean positive tests require a valid witness and do not require that it be the nearest.
