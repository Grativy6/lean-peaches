# Who needs thirteen? · Proof and replay map

[Guide](README.md) · [Reader](index.html) · [Argument](ARGUMENT.md)

## About this study

23 December 2026 · Christopher D. Pang with Hearthline. The namespace is `Window.Addresses`. The six input modules with the prefix `Window.OddSurvey` use the separately named edition of the seventeenth block.

| Question | Lean source |
| --- | --- |
| What does each sample buy? | [Prices](NodePrice.lean), [coverage](VariableCover.lean), [interpolation](WeightedFormula.lean), [weak separation](WeakSplit.lean), [sharp family](ThresholdEdge.lean) |
| Why does one bit always lift? | [Products](DifferenceProducts.lean), [exact slope](LocalDigits.lean), [next digit](KeepGoing.lean), [full recovery](ExactProfiles.lean) |
| How much must survive? | [General lower bound](OneBitShort.lean), [known scale](ScaleFloor.lean), [monotone alternatives](IntegerModels.lean), [integer controls](FriendlyCounter.lean), [exact test](WhatMustTravel.lean) |
| Is a different list cheaper? | [Pairwise agreement](SharedAddresses.lean), [the 351-bit plan](LocalBudget.lean), [all valid lists](NoCheaperList.lean) |
| When does the count settle? | [Counting a class](CellSize.lean), [overlap](LastOverlap.lean), [first stable width](FirstStable.lean), [actual meter](PublicMeter.lean) |
| What happens one step earlier? | [Touching](Touching.lean), [pair price](PriceOfPair.lean), [subtraction](MeterPair.lean), [twelve and thirteen](ThirteenZeros.lean) |
| Which checks cost nothing? | [Zero charge](FreeAddress.lean), [responsive positions](Responsive.lean), [binary digits](BlankPlaces.lean), [powers of two](PowersOnly.lean), [existence and converse](FreeFamily.lean) |
| What does this say at 137? | [Short witnesses](ShortTable.lean), [all 274-zero rows](LongVoices.lean), [lengths](ShortAndLong.lean), [future traces](Receiver.lean) |
| What does this buy for even k? | [Seven comparison tables](MoreClocks.lean), [necessary gaps](RowReturn.lean), [exact test and false lead](BothDirections.lean) |

## Replay

[Compiler](lean-toolchain) · [Mathlib pin](lakefile.toml) · [Joint pins](all-pins.json) · [Replay](all-replay.json) · [Driver](check.py).

Python 3.11 or later, the pinned Lean and Mathlib, Bash, leanexport, leanchecker and lean4lean are used for the full check. The [driver](check.py) resolves the pinned inputs from the other study folders. Run these commands from the study folder, omitting `lake env` when the pinned environment is already active.

```sh
lake env python3 -B check.py --compile-only
lake env python3 -B check.py --controls
python3 -B survey.py
python3 -B render.py
node browser.cjs
```

The full check compiles 142 sources, checks the axioms reported for 225 named theorems and replays one export in both readers. Compile-only skips both export readers. [Controls](controls.sh) include twelve deliberate errors. The [initial 218](AddressPriceAudit.lean) have a separate [input list](pins.json) and [record](replayed.json), selectable with `--core` without controls. The [seven receiver statements](FlowPriceAudit.lean) bring the total to 225.

[Integer checks](survey.py) recompute [the data](cells.json). The [page builder](render.py) checks the [template](reader.in) against the bundled page. The last command uses Chrome and Playwright for [interface tests](browser.cjs). The page itself works offline.

## Unresolved

The short records and costs concern the specified witness test. The two readers share one export. The displayed integer comparisons are examples separate from the general proofs.
