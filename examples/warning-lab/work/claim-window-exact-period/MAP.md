# Exact periods · Replay map

23 December 2026 · Christopher D. Pang with Hearthline. [Guide](README.md) · [Experiment](index.html) · [Argument](ARGUMENT.md).

| Claim | Lean |
| --- | --- |
| Turn future equality into a finite set of divisibilities | [DifferencesAt](DifferencesAt.lean) |
| Recover the prime exponent charges in both directions | [ColumnTest](ColumnTest.lean) |
| Find every period and the least positive one | [ClockPeriod](ClockPeriod.lean) |
| Compute the exact common divisor and sharp scaling | [ExactLoss](ExactLoss.lean) |
| Compare arbitrary starts, k readings and the worst-case lower bound | [WholeTrace](WholeTrace.lean) |
| Transfer the restriction at odd hits and check examples | [OddEcho](OddEcho.lean) · [PeriodCases](PeriodCases.lean) |

## Replay

[Lean version](lean-toolchain) · [Mathlib](lakefile.toml) · [Inputs](pins.json) · [Inventory](PeriodAudit.lean) · [Recorded replay](replayed.json) · [Driver](check.py).

With Python 3.11+, Lean 4.37.0-rc1 and the pinned Mathlib available in the build environment, run the following commands here. The complete replay uses leanexport, leanchecker, lean4lean and Bash. Both kernel readers use a common export. The [controls](controls.sh) include six deliberate errors.

```sh
lake env python3 -B check.py --compile-only
lake env python3 -B check.py --controls
python3 -B survey.py
node browser.cjs
```

[Integer checks](survey.py) use binomial sums directly. [Display tests](browser.cjs) use local Chrome and Playwright. The reader operates offline. These finite checks and the Lean theorems have separate scopes.

## Unresolved

The universal k bound concerns all moduli together. A particular modulus may require fewer readings.
