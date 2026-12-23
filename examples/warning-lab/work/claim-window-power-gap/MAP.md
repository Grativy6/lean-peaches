# A power beyond the square · Source map

## About this study

23 December 2026 · Christopher D. Pang with Hearthline. [Summary](README.md) · [Argument](ARGUMENT.md) · [Offline reader](index.html) · [Unsigned sample](k17.bin).

All new declarations live in `Window.PowerGap`. The [driver](check.py) resolves the pinned inputs from the other study folders. Those supply the fixed-width contract, binomial identities, earlier exclusion bounds, factor-pair counting and underlying sieve.

| Start here | Files and checked statements |
| --- | --- |
| Does the original warning cost a bit? | [PowerLaw](PowerLaw.lean) · `power_all`, `power_long`, `power_main`, `either_price`, `binomial_price` |
| What is covered at a requested size? | [PowerEscape](PowerEscape.lean) · `at_scale`, `fixed_window`, `big_multiplier`, `seventeen_again`. [TestWindow](TestWindow.lean) · `binomial_multiple`, `classify`, `seventeen_at_boundary` |
| Where is the main contradiction? | [Unsustainable](Unsustainable.lean) · `Run.pressure` and `Run.impossible` |
| How are the prime powers charged? | [ChargeOnce](ChargeOnce.lean) · `cap`. [FinalBand](FinalBand.lean) · `Run.outside`, `Run.billable` |
| What fixes the numerical scale? | [Powers](Powers.lean), [ScalePlan](ScalePlan.lean), [RowsAtScale](RowsAtScale.lean) · `Run.frame`, `Run.clocked`, `Run.middle` |
| How can the sieve count many intervals at once? | [Pooled](Pooled.lean) · `one_error`, `pooled_error`, [SieveCost](SieveCost.lean), [MiddlePrice](MiddlePrice.lean) |
| What improves the prime estimate? | [StrongerMass](StrongerMass.lean) · `more_mass`, [PriceTag](PriceTag.lean) · `booking` |
| Why do integer crossings behave? | [GridSlope](GridSlope.lean), [Separated](Separated.lean), [OneBlock](OneBlock.lean) · `chunk` |
| What about unusually short steps? | [Sweep](Sweep.lean), [RareStarts](RareStarts.lean), [Rounding](Rounding.lean) · `combined` |

## Reproduce

[Lean version](lean-toolchain) · [Mathlib pin](lakefile.toml) · [Final inputs](final-pins.json) · [Target inventory](PowerAudit.lean) · [Replay](final-replay.json) · [Driver](check.py).

Use Python 3.11+, Bash, the pinned Lean and Mathlib, leanexport, leanchecker and lean4lean. Run from the study folder. Omit `lake env` with the pinned environment already active. The driver also resolves the same prior files in the surrounding study folders.

```sh
lake env python3 -B check.py --compile-only
lake env python3 -B check.py --controls
python3 -B survey.py
python3 -B render.py
node browser.cjs
```

The full replay compiles 84 inputs and checks dependency reports for 90 named theorems. The only permitted axioms are propext, Classical.choice and Quot.sound. Two readers check the same export. Compile-only skips the export checks. [Controls](controls.sh) include 38 positive examples and 12 deliberate false statements. The special block with N = q³ and x = q² is checked for every positive q.

The [finite arithmetic survey](survey.py) regenerates [the display data](cells.json) and the unsigned integer. Its variable-slope probes illustrate block choices. The [page builder](render.py) uses the [template](reader.in). The optional [browser check](browser.cjs) requires Playwright and Chrome. It compares the downloaded sample with the supplied file and checks the preceding integer as well. The reader itself works offline.

## Unresolved

The Lean conclusions cover the mathematical report count. The browser arithmetic and serialization are separate tests. The exponent and constants are sufficient and may improve further. An upper stopping rule that works for every remaining even allowance has yet to be established.
