# The seventeenth block · Replay map

[Guide](README.md) · [Interactive comparison](index.html) · [Argument](ARGUMENT.md)

## About this study

23 December 2026 · Christopher D. Pang with Hearthline. The two claims can be read separately. The 137-swap classification in [All137](All137.lean) uses interpolation. The sharp block comparison in [SharpCut](SharpCut.lean) explains a failed local prediction.

## Find a proof

| Question | Lean source |
| --- | --- |
| How many odd changes are settled? | [Through137](Through137.lean) · `Window.OddSurvey.odd_through_137` |
| What forces 275? | [All137](All137.lean) · `one_hundred_thirty_seven`, `narrow_hit`, `early_low` |
| Why do the samples cover all rows? | [Monic polynomial](MonicSamples.lean), [distance products](Crowding.lean), [finite list](DeepList.lean) · `Pack.cover` |
| What if two samples are missing? | [Remainder](MissingTwo.lean), [cover](PairCover.lean), [three values](ProbeThree.lean), [square test](PairDecision.lean), [91 and 123](TwoPairs.lean) |
| Where are the other witness lists? | [13–25](Batch13.lean), [31–63](Batch31.lean), [65–81](Batch65.lean), [83–99 except 91](Batch83.lean), [101–117](Batch101.lean), [119–135 except 123](Batch119.lean) |
| What about 1 through 11 and the gaps at 27 and 29? | [Combined proof](Through137.lean), using the earlier Warnings, FiveSwaps, SevenSwaps, NineSwaps and FindAll modules |
| What happens when blocks repeat? | [Factor out crossings](Blocks.lean), [sum the blocks](Sheet.lean), [tail](LastPiece.lean), [complete blocks](PriorPiece.lean) |
| How much resolution is lost? | [Shift](BinomialShift.lean), [local factorization](CutAt.lean), [slope](LocalRate.lean), [exact comparison](RootComparison.lean), [other classes](OtherResidues.lean) |
| How many candidates fit? | [Safe range](SafeRange.lean), [row bound](RowsPerBlock.lean) · `Window.Many.rows_count` |
| Can one observation expose a whole class? | [Leading coefficient](FirstOrder.lean), [common slope](CommonSlope.lean), [observable bit](LeadingBit.lean), [sharp cutoff](SharpCut.lean) |

## Replay

[Lean version](lean-toolchain) · [Mathlib pin](lakefile.toml) · [108 sources](pins.json) · [206 named results](ManyAudit.lean) · [Replay driver](check.py) · [Recorded evidence](replayed.json).

Use Python 3.11 or later and the specified Lean and Mathlib environment. The full replay needs Bash, leanexport, leanchecker and lean4lean. The two readers share one export. The [driver](check.py) resolves the pinned inputs from the other study folders. It checks every source digest before building. The fast pass skips the export checks.

```sh
lake env python3 -B check.py --compile-only
lake env python3 -B check.py --controls
python3 -B survey.py
python3 -B build_tables.py
python3 -B render.py
node browser.cjs
```

Omit `lake env` if the matching tools and cached libraries are already on the paths. The [controls](controls.sh) include twelve deliberately false claims. [Search and arithmetic](survey.py) reconstruct [display data](cells.json). [Regenerate the tables](build_tables.py) to compare their contents and the list in All137. [Render](render.py) compares the page with its [template](reader.in). Existing different files cause a failure. Only [display checks](browser.cjs) need Chrome and Playwright.

## Unresolved

The search proposes witnesses. Lean checks their adequacy and the resulting statements. Search performance, finding a sufficient list at every k, and the browser implementation lie outside the formal proof.
