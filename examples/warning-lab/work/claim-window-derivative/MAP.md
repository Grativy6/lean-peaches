# Three widths · Proof and replay map

## About this study

22 December 2026 · Main-room Hearthline for Chris Pang. [Guide](README.md) · [Argument](ARGUMENT.md) · [Experiment](index.html). Local continuation using Room A’s binary-root results and earlier CLEAN PEACHES work on ordinary rows.

| Question | Lean source |
| --- | --- |
| How much agreement does one lift give? | [LocalSlope](LocalSlope.lean), [Copies](Copies.lean), [FirstMatch](FirstMatch.lean) and [DerivativeGate](DerivativeGate.lean) |
| Exactly which rows pass? | [ExactBalls](ExactBalls.lean) includes `all_passes`, `union_eq` and `count`. [NeverEmpty](NeverEmpty.lean) covers every positive allowance. |
| When is there one label per root? | [ArbitraryShift](ArbitraryShift.lean) and [SharpWindow](SharpWindow.lean). [Threshold](Threshold.lean) gives the minimum depth, its eventual formula and the three-count decision procedure at any depth. |
| Why do the zeros of k count the cheapest roots? | [LiftPrice](LiftPrice.lean), [SimpleAddresses](SimpleAddresses.lean), [FirstLayer](FirstLayer.lean) |
| Can we read the whole histogram from ordinary integer counts? | [TwoCounts](TwoCounts.lean) and [Survey](Survey.lean) |
| Can we use smaller thresholds? | [Branch](Branch.lean) and [SeedPrices](SeedPrices.lean) give a second, local certificate. |
| What do three neighboring widths tell us? | [ThreeWidths](ThreeWidths.lean), [complete profiles for 14 and 46](Examples.lean) and [all powers of two](DyadicWindow.lean) |

## Replay

[Lean version](lean-toolchain) · [Mathlib revision](lakefile.toml) · [Input pins](pins.json) · [Driver](check.py) · [Axiom inventory](DerivativeAudit.lean) · [Recorded result](replayed.json).

In a matching Lake environment with Python 3.11 or newer, leanexport, leanchecker and lean4lean on the path, run from this folder. The driver uses cached dependencies. Allow several GiB of memory. Earlier inputs are shared across the study folders. The copy resolves those files from the adjacent studies. The 19 new proof files and their inventory are compiled together with the earlier files in a fresh folder.

```sh
lake env python3 -B check.py --compile-only
lake env python3 -B check.py
python3 -B survey.py
python3 -B render.py
node browser.cjs
```

Both readers consumed the same proof export. The 138 target reports contain only subsets of propext, Classical.choice and Quot.sound. [Controls](controls.sh) use a fresh TESTDIR with the compiled modules on LEAN_PATH. They include 20 expected successes and eight expected failures.

[Integer scan](survey.py) · [Data](cells.json) · [Page source](reader.in) · [Assembler](render.py) · [Offline browser checks](browser.cjs). The scan uses a Pascal recurrence modulo the requested power of two, rechecks every passing row by direct summation, reconstructs derivative orders at lifted integer representatives and then compares the earlier Lean seed tables. Browser tests use Node, Playwright and Chrome.

## Unresolved

The two readers check a common mathematical statement. The choice of the observation, agreement with the intended warning rule and the browser implementation are separate review tasks. For general k the explicit certificate can be too large for a direct scan.
