# Beyond every fixed multiple · Proof map

## About this study

23 December 2026 · Christopher D. Pang with Hearthline. [Result](README.md) · [Mathematics](ARGUMENT.md) · [Interactive reader](index.html).

The declarations are in `Window.FactorGap`. The earlier count, width, linear gap and binary trace results are imported. The [driver](check.py) resolves the pinned inputs from the other study folders.

| Question | Source and entry points |
| --- | --- |
| Which rows are covered? | [QuadraticGap](QuadraticGap.lean) · `alternative`, `all_rows`, `binomial_rows`, `any_multiple`, `either_size`, `very_large_example` |
| Which prime has to disagree? | [OneDissent](OneDissent.lean) · `dissent`, `every_323`, `eleven_zeros`. The prime-existence theorem allows the prime to depend on the candidate exponent. |
| What does a large prime learn? | [LargeFactor](LargeFactor.lean) · `Later.of_power`, [ForcedCycle](ForcedCycle.lean) · `Later.forced` |
| How many primes can agree? | [Spacing](Spacing.lean), [IntervalPairs](IntervalPairs.lean), [Lanes](Lanes.lean) · `one_quotient`, [Counts](Counts.lean), [PrimeCost](PrimeCost.lean) · `obstruction` |
| What forces the quadratic scale? | [DivisorCount](DivisorCount.lean), [DepthScale](DepthScale.lean), [Needed](Needed.lean), [StretchBinom](StretchBinom.lean), [ShortBudget](ShortBudget.lean) · `Scale.short` |
| When does 256 suffice? | [GapMeter](GapMeter.lean), [QuarterCut](QuarterCut.lean), [LongRows](LongRows.lean) · `long_size` |
| What survives every binary ending? | [TwinDials](TwinDials.lean), [WithinEnding](WithinEnding.lean), [DistantView](DistantView.lean), [ExtraMemory](ExtraMemory.lean) · `need_323`, `nine_private`, `no_binary_decoder`, `at_seventeen`, `at_forty_two` |
| Which estimates are sharp? | [TwoTwentyNines](TwoTwentyNines.lean) · `best_integer`, `twenty_nine`, `best_log_integer` |

## Replay

[Compiler](lean-toolchain) · [Mathlib](lakefile.toml) · [Final inputs](final-pins.json) · [Axioms and replay](final-replay.json) · [Driver](check.py)

Use Python 3.11+, Bash, the pinned Lean and Mathlib, leanexport, leanchecker and lean4lean. In the extracted folder with those dependencies available, run the following. Omit `lake env` if the pinned Lean environment is already active.

```sh
lake env python3 -B check.py --compile-only
lake env python3 -B check.py --controls
python3 -B survey.py
python3 -B render.py
node browser.cjs
```

The full run builds 49 inputs and checks 113 named results from [GapAudit](GapAudit.lean), [DialsAudit](DialsAudit.lean) and [PeakAudit](PeakAudit.lean). Only propext, Classical.choice and Quot.sound are allowed. Both proof readers use the same export. Compile-only skips the export. [Controls](controls.sh) cover 34 examples and 12 deliberate errors.

[Integer checks](survey.py) recalculate the [display data](cells.json). The [page builder](render.py) uses the [template](reader.in). [Browser checks](browser.cjs) require Playwright and Chrome. The page itself needs no dependencies.

## Unresolved

The two-clock test proves impossibility on a conflict. A compatible exponent alone does not certify the full count. The gap theorem does not yet give an upper stopping point for general even allowances.
