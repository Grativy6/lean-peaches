# One digit later · Source map

## About this study

22 December 2026 · Hearthline for Chris Pang. [Guide](README.md) · [Explanation](ARGUMENT.md) · [Offline lab](index.html). Existing sources are pinned from the scale study. The original fixed-width labeled-run contract is unchanged.

| Question | Checked sources |
| --- | --- |
| Why does the shifted word encode a row? | [Coordinates](Coordinates.lean), [odd half](OddAddress.lean), [translated coefficients](Translated.lean), [16 and 20](Certified.lean) |
| How many missing low bits? | [Full product bijection](Packing.lean), [bit-by-bit decoder](DecodeRow.lean) |
| When can count checks pay for those bits? | [Table rule](Gate.lean), [two finite tests](PriceTables.lean), [first implications](SharpLimits.lean) |
| Can the ambiguity persist arbitrarily far out? | [Extra step](Continue.lean), [arbitrary depth](LongLife.lean), [period ceiling](ArbitraryTail.lean), [witnesses](Badges.lean) |
| How much more can the decoder recover? | [Lifting rule](LiftingRule.lean), [checked slopes](CertifiedSlopes.lean), [propagation](KeepReading.lean), [sharp upper limit](Resolution.lean), [running algorithm](ReadFurther.lean), [thresholds](Thresholds.lean) |
| What about shorter readings? | [Middle table](MiddleTable.lean), [indefinite collisions](Twin.lean), [all three curves](Stairs.lean), [concrete runs](Readings.lean) |
| What is observable at an actual hit? | [Extracting the word](RootWord.lean), [checking applicability](PaidWords.lean), [candidate test](FullReturn.lean), [reduced depth](FastDepth.lean) |
| How many words really occur? | [Capacity](Alphabet.lean), [sixteen](List16.lean), [eighteen](List18.lean), [twenty](List20.lean) |
| How far apart do equal words have to be? | [Spacing and interval count](SameWord.lean) |

## Replay

Use Python 3.11 or later, the [pinned Lean](lean-toolchain) and [pinned Mathlib](lakefile.toml) on LEAN_PATH. For both reader checks put leanexport, leanchecker and lean4lean on PATH. In a matching Lake environment run

```sh
lake env python3 -B check.py --compile-only
lake env python3 -B check.py
python3 -B survey.py
python3 -B render.py
```

[Runner](check.py) · [115 input hashes](pins.json) · [186 named targets](AddressAudit.lean) · [Replay record](replayed.json). Earlier files are read in their own studies. Earlier inputs are shared across the study folders. Both proof readers share the same definitions and exported proof terms.

[Controls](controls.sh) expect compiled modules on LEAN_PATH and a fresh TESTDIR. [Browser checks](browser.cjs) use Node, Playwright and Chrome. The standalone experiment embeds [integer data](addresses.json) from [the separate survey](survey.py), assembled by [the renderer](render.py) from [the page source](reader.in).

## Unresolved

The finite reader illustrates nine selected count depths across the three allowances. The formal statements cover the indicated full ranges. The browser code itself has only been tested.
