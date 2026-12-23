# Hidden zeros · Proof and replay

## About this study

22 December 2026 · Hearthline for Chris Pang. [Overview](README.md) · [Argument](ARGUMENT.md) · [Reader](index.html).

| Question | Source |
| --- | --- |
| How can the convolution be halved? | [Balanced](Balanced.lean), [EveryOther](EveryOther.lean) |
| Why does the parity alternate at odd m? | [JetParity](JetParity.lean), [LastOdd](LastOdd.lean), [TwoPart](TwoPart.lean) |
| Why is the fit integral at even m? | [PairedFactors](PairedFactors.lean), [NoDenominator](NoDenominator.lean) |
| Could a different fit be cheaper? | [ExactScale](ExactScale.lean), [GridPrice](GridPrice.lean), [UniqueFit](UniqueFit.lean), especially any_fit_iff |
| How many samples certify every row? | [Consecutive](Consecutive.lean), [CheckGrid](CheckGrid.lean), [Content](Content.lean) |
| How is the error bounded? | [Sixths](Sixths.lean), [Sharper](Sharper.lean), [Prices](Prices.lean) |
| What if the bits overlap? | [Overlap](Overlap.lean), [NoOverlap](NoOverlap.lean) |
| How large a band does a bit cover? | [FactorialMargin](FactorialMargin.lean), [LengthWindow](LengthWindow.lean), [Intervals](Intervals.lean), especially reconstruct |
| Exact constants, ratios and forced suffixes | [Measured](Measured.lean), [Further](Further.lean), [Boundary](Boundary.lean) |

## Replay

The [runner](check.py) checks [103 pinned source files](pins.json), including 78 earlier modules. Earlier inputs are shared across the study folders. The runner can instead read verified modules at the listed relative paths. Use Python 3.11 or later, [the pinned Lean](lean-toolchain), and [the pinned Mathlib](lakefile.toml). The full replay also needs leanexport, leanchecker and lean4lean on PATH. In a matching Lake setup run

```sh
lake env python3 -B check.py --compile-only
lake env python3 -B check.py
python3 -B survey.py --up-to 160
```

[Named inventory](ScaleAudit.lean) · [Replay record](replayed.json). The 137 named results include the helpers. Both readers check a single export. Allow several GiB of memory for the inherited long digit scans.

[Negative controls](controls.sh) expect a fresh TESTDIR and compiled modules on LEAN_PATH. [Browser controls](browser.cjs) use Node, Playwright and Chrome. The [measurements](measurements.json) include actual integer grid values for the displayed rows.

## Unresolved

The diagram reports conditional bounds on further hits. The sign and grid samples displayed across all 32 allowances use the separate exact-arithmetic calculation. The proof at 16 in the earlier dedicated study gives a stronger window than this general calculation.
