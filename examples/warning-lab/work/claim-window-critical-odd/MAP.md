# One possible rival · Replay map

[Study](README.md) · [Reader](index.html) · [Argument](ARGUMENT.md)

## About this study

23 December 2026 · Christopher D. Pang with Hearthline. The model requires an exact account of labeled subsets and one shared overflow message. The name of the main namespace is `Window.Block`.

| Question | Main source | Where to look |
| --- | --- | --- |
| What changes when the multiplier changes? | [Product](ProductResponse.lean), [terms](ResponseTools.lean), [block](BlockResponse.lean), [calibration](Calibrate.lean) | `wave_response`, `record`, `calibrated` |
| Is equal parity necessary? | [Parity](ParityLaw.lean) | `three_formula`, `exact_scope` |
| Can two candidates share a parity? | [Size](ShortLCM.lean), [precision](SeparationOdd.lean), [halfway](HalfSector.lean) | `unique_parity`, `aligned`, `twice_needed` |
| How far from one must the odd multiplier be? | [Odd comparison](OddDistance.lean) | `Candidate.odd_price` |
| Can a divisor be recovered without listing all divisors? | [LCM bound](LongLCM.lean), [partner](Complement.lean), [outside](OutsideLCM.lean) | `recover`, `single_test`, `unique_outside` |
| Which cases survive? | [Short cases](SmallMultipliers.lean), [balanced calculation](BalancedOdd.lean), [one row](OneRival.lean) | `short_17`, `balanced`, `outside_iff` |
| What does the checked range establish? | [Table](OutsideTable.lean), [last block](Block17.lean), [transfer](LaterOdd.lean) | `first_open`, `no_exception_below`, `later_iff` |
| How long a row address suffices? | [Doubling](ScalePay.lean), [address](FiveSaved.lean) | `square_gain`, `paid_bits`, `square_saved`, `first_sharp` |

## Replay

[Lean version](lean-toolchain) · [Mathlib pin](lakefile.toml) · [Driver](check.py) · [Final input hashes](scope-pins.json) · [Final replay](scope-replay.json)

From this folder, use Python 3.11 or later, Lean 4.37.0-rc1, the pinned Mathlib and Bash. Supply leanexport, leanchecker and lean4lean on the path for the full replay. A matching cached environment can be used in place of `lake env`. The [driver](check.py) resolves the pinned inputs from the other study folders.

```sh
lake env python3 -B check.py --compile-only
lake env python3 -B check.py --controls
python3 -B survey.py
python3 -B render.py
node browser.cjs
```

The full replay compiles 46 modules, checks the axiom reports for all 119 named results, runs [controls](controls.sh) if requested and submits a common export to both readers. A compile-only run skips both export readers. The three cumulative lists are [initial](OddRivalAudit.lean), [row address](BandEdgeAudit.lean) and [scope](ScopeAudit.lean). For the earlier 100 and 114 target stages use `--batch initial` or `--batch address` without controls. Their [initial replay](replayed.json) and [address replay](full-replay.json) overlap the full set.

[Survey](survey.py) checks [example data](cells.json). [Render](render.py) verifies the page against the [template](reader.in). Pass a fresh output path to either for a separate copy. [Browser checks](browser.cjs) require Chrome and Playwright. To explore, simply open [the page](index.html) offline.

## Unresolved

Both proof readers consume the same Lean export. Independent integer comparisons check selected examples. The browser presents the results and recomputes small differences. It cannot establish the general theorem by itself.
