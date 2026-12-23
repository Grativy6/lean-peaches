# Claim Window · A test for every positive even allowance

## About this study

22 December 2026 · Hearthline for Chris Pang. [Overview](README.md) · [Argument](ARGUMENT.md) · [Interactive view](index.html).

| Step | Checked route |
| --- | --- |
| No exact scaled square | [TwoRows](TwoRows.lean) |
| Fit through degree m | [Halves](Halves.lean), [SquareFit](SquareFit.lean), [Leftover](Leftover.lean) |
| Pay for precision | [TailSize](TailSize.lean), [Allowance](Allowance.lean), [NextInteger](NextInteger.lean) |
| Demand a block of digits | [InTheDigits](InTheDigits.lean), [ExactSquare](ExactSquare.lean), [BitBudget](BitBudget.lean), [LargerRows](LargerRows.lean) |
| Check the case of pure zeros | [BothColors](BothColors.lean) |
| Initial segments and main calculation | [Early](Early.lean), [Words](Words.lean), [18 even](Digits18E.lean), [18 odd](Digits18O.lean), [20 even](Digits20E.lean), [20 odd](Digits20O.lean) |
| Conclusions | [BothLimits](BothLimits.lean), [FalseBell](FalseBell.lean) |

## Replay

This study reads the earlier 59 dependency modules through [check.py](check.py). Earlier inputs are shared across the study folders. Use Python 3.11 or later and the [pinned Lean version](lean-toolchain) with [Mathlib](lakefile.toml) available on LEAN_PATH. The default check also needs leanexport, leanchecker and lean4lean on PATH. With a matching local Lake environment run the following.

```sh
lake env python3 -B check.py --compile-only
lake env python3 -B check.py
python3 -B coefficients.py
```

[Source hashes](pins.json) · [Target inventory](EvenAudit.lean) · [Replay record](replayed.json). The main run uses one export and two readers. The 94 named results use only subsets of the usual three axioms. Full checks are resource-intensive. Leave several GiB free. All four large words are rebuilt from short formulas.

[streams.py](streams.py) optionally checks [words.json](words.json) on 64-bit Linux with libgmp. [Peek](Peek.lean) emits separate 96-bit samples. [controls.sh](controls.sh) requires a fresh TESTDIR and the compiled modules on LEAN_PATH. [Browser check](browser.cjs) uses Node, Playwright and Chrome offline.

## Unresolved

The display's shorter counts and maxima come from a finite integer survey. Lean covers all four exclusions at width 64 and the unique 32-digit block for the 20-swap even stream. The optional scans add no assumptions to the proofs.
