# Two readings of 968 · Proof map

## About this study

23 December 2026 · Christopher D. Pang with Hearthline. [Findings](README.md) · [Walkthrough](ARGUMENT.md) · [Offline reader](index.html). The proofs are in `Window.Spill`.

| Question | Lean sources |
| --- | --- |
| What remains when k − 2 addresses are known? | [QuadraticLift](QuadraticLift.lean), [ThreeProbes](ThreeProbes.lean) · `Proof.fits` |
| Which classes stop and which can continue? | [LastingDepth](LastingDepth.lean), [LiveRate](LiveRate.lean), [RowClass](RowClass.lean) · `bounded_zone`, `live_rate`, `Live.unique` |
| How many positions actually fit? | [Occupancy](Occupancy.lean), [BinaryCut](BinaryCut.lean), [AllDepths](AllDepths.lean) · `table`, `first_stable`, `cost_at` |
| What makes the last possible depth exact? | [PeakShape](PeakShape.lean), [PeakTest](PeakTest.lean), [MissingPair](MissingPair.lean) · `peak_iff`, `roof` |
| Which six input certificates pass? | [14](Plan14.lean), [29](Plan29.lean), [46](Plan46.lean), [27](Plan27.lean), [91](Plan91.lean), [123](Plan123.lean) |
| Where do the temporary matches go? | [SixCeilings](SixCeilings.lean), [LastFork](LastFork.lean), [SixTurns](SixTurns.lean), [TwoPeaks](TwoPeaks.lean) |
| Which row endings could earn a warning? | [AddressList](AddressList.lean) · `exact_list`, `matching`, `required`, then `gate14` through `gate123` in [TwoPeaks](TwoPeaks.lean) |
| Can the count resume? | [ReturnBit](ReturnBit.lean) · `remembered`, `one_bit`, `constraints`. [OnlyQuestion](OnlyQuestion.lean) · `no_shorter`, `four_iff`, `two_digits`, `bare_count_fails` |

## Replay

[Compiler](lean-toolchain) · [Mathlib pin](lakefile.toml) · [Driver](check.py) · [Source hashes](all-pins.json) · [Joint record](all-replay.json).

Use Python 3.11+, Bash, pinned Lean and Mathlib, leanexport, leanchecker and lean4lean. The [driver](check.py) resolves the pinned inputs from the other study folders. From the extracted study folder, with the dependencies available, use these commands. Omit `lake env` in an already configured environment.

```sh
lake env python3 -B check.py --compile-only
lake env python3 -B check.py --controls
python3 -B build.py
python3 -B survey.py
python3 -B render.py
node browser.cjs
```

The full replay compiles 145 inputs and checks the reported axioms of 151 named results before two readers check one shared export. Compile-only skips the export checks. The [initial audit](SpillAudit.lean) has [its own pins](pins.json) and [record](replayed.json) for the first 132 results, accessible via `--core` without controls. The [additional audit](ReturnAudit.lean) includes the 19 results about the count. [Controls](controls.sh) cover 46 examples and 14 deliberate errors.

The [generator](build.py) reproduces the plans and [chart data](cells.json). The generator proposes witnesses. Lean verifies them. The [separate integer check](survey.py) walks 35,815,424 rows, including each first stable period. [Page assembly](render.py) uses the [template](reader.in). The optional [browser checks](browser.cjs) use Playwright and Chrome. The reader itself needs neither a server nor an internet connection.

## Unresolved

The chart and the Python controls illustrate specific cases. All-depth claims come from Lean. Generalizing the four-beat question to other limits and classifying actual warning events are separate problems.
