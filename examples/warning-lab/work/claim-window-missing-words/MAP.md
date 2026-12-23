# Missing readings · Source and replay map

## About this study

22 December 2026 · Main-room Hearthline for Chris Pang. [Guide](README.md) · [Derivation](ARGUMENT.md) · [Experiment](index.html).

| Route | Source |
| --- | --- |
| Ordinary addresses, late representatives and whether two readings agree | [Buckets](Buckets.lean) |
| Two-sample test and its converse | [Catch](Catch.lean), [ExactSieve](ExactSieve.lean) |
| Stable witness lists | [Endless](Endless.lean), [14](Seeds14.lean), [46](Seeds46.lean), [short transition](ShortBand.lean) |
| Connecting every positive k to its actual binary roots | [RootWindow](RootWindow.lean), [Zoom](Zoom.lean) |
| Counting square-fit words and testing faithfulness for k twice odd | [OneToOne](OneToOne.lean) |
| Precision, the last passing width and its failure one step later | [PlateauCount](PlateauCount.lean), [Held](Held.lean), [Loose](Loose.lean), [Windows](Windows.lean) |
| Exact classification and deceptive totals | [Labels](Labels.lean), [ShortCuts](ShortCuts.lean), [FalseTotals](FalseTotals.lean), [Ghost](Ghost.lean) |
| Distinguishing the original row | [SameBranch](SameBranch.lean), [HalfwayEcho](HalfwayEcho.lean), [LastPlace](LastPlace.lean) |
| All later 46-swap hits and the one-question test | [LaterLabels](LaterLabels.lean), [SkipAhead](SkipAhead.lean) |
| Reading directly from a power-of-two exponent | [FortySixCost](FortySixCost.lean), [FromExponent](FromExponent.lean) |
| Numerical control and six-bit report | [Bit101](Bit101.lean), [SixBits](SixBits.lean) |

## Replay

Use Python 3.11 or later with [Lean](lean-toolchain), [pinned Mathlib](lakefile.toml), leanexport, leanchecker and lean4lean. Run from this folder in a matching Lake environment. The two proof readers consume the same export. Set aside several GiB of memory. The larger earlier scans and the binary-root arguments are rebuilt.

```sh
lake env python3 -B check.py --compile-only
lake env python3 -B check.py
python3 -B survey.py
python3 -B render.py
```

[Input hashes](pins.json) · [Runner](check.py) · [Inventory](MissingAudit.lean) · [Recorded checks](replayed.json). Earlier inputs are shared across the study folders. It resolves them relative to the other local studies. The 27 new mathematical modules have a separate audit driver. Old dependencies with identical filenames are selected by provenance and byte hash.

[Additional Lean checks](controls.sh) require a fresh TESTDIR and the compiled modules on LEAN_PATH. The [survey](survey.py) records [the two charts](cells.json). [render.py](render.py) embeds the charts into [the reader source](reader.in). [Browser checks](browser.cjs) use Node, Playwright and Chrome, offline.

## Unresolved

The charts use finite arithmetic and software tests. The theorems apply to all input lengths in their stated scope. The inspector labels a promised hit but does not certify a hit by the label alone.
