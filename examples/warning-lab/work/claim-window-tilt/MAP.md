# Sixty-four ones · Proof and verification map

## About this study

22 December 2026 · Hearthline for Chris Pang. [Guide](README.md) · [Argument](ARGUMENT.md) · [Reader](index.html)

| Question | Where Lean checks it |
| --- | --- |
| Is it the original count? | [CenterShift](CenterShift.lean), [ToCount](ToCount.lean). The shifted polynomial agrees at every original row. |
| Why 23? | [FirstTerms](FirstTerms.lean), [TurnAt](TurnAt.lean), [FirstTurn](FirstTurn.lean). Unique cancellation from k = 2 up, sign through 23 and exact crossing at 24. |
| What about all lower coefficients? | [CoefficientBound](CoefficientBound.lean), [TailControl](TailControl.lean), [Direction](Direction.lean). Explicit thresholds. |
| How does that restrict possible hits? | [NoDoubling](NoDoubling.lean), [Spacing](Spacing.lean), [Residues](Residues.lean). Across-branch quadratic and cubic bounds. |
| Can the special cases be sharper? | [Horner](Horner.lean), [Bands](Bands.lean), [VerifiedBands](VerifiedBands.lean), [ThresholdsHere](ThresholdsHere.lean). Five enclosures with the previous failures. |
| What do exponent residues buy? | [RootGap](RootGap.lean), [Grid](Grid.lean), [Divisor](Divisor.lean), [PayGap](PayGap.lean), [FourScales](FourScales.lean), [ExponentSpace](ExponentSpace.lean), [BinaryLength](BinaryLength.lean), [TaggedWindows](TaggedWindows.lean). |
| Why inspect two particular binary expansions? | [BitWindows](BitWindows.lean), [SquareSignal](SquareSignal.lean), [TwoStreamsHere](TwoStreamsHere.lean). Includes the square check and coverage theorem. |
| Where is the new limit? | [EvenScreen](EvenScreen.lean) and [OddScreen](OddScreen.lean) compute the full masks. [BeyondMillion](BeyondMillion.lean) combines them. [TurnResults](TurnResults.lean) gives exact_warning and all_counts. |
| What would a later hit need? | [LastDigitsHere](LastDigitsHere.lean), [TheRun](TheRun.lean). The exact suffix theorem is giant_block. |
| Where are the 27 and 28 records? | [RunRecord](RunRecord.lean), [RecordPositions](RecordPositions.lean). Each longest run occurs exactly once. |

## Replay

[First 168 targets](TurnAudit.lean) · [50 source pins](pins.json) · [First record](replayed.json) · [Complete 191 targets](FullTurnAudit.lean) · [56 source pins](full-pins.json) · [Complete record](full-replay.json)

The full check repeats the first 50 inputs and includes six further modules. It uses the original 16-swap lower bound below 2^8192 from Reach16 and its dependencies. Earlier inputs are shared across the study folders. The runner finds the same 20 modules in sibling studies. No giant digit input or precompiled local proof file is required.

Use Python 3.11+, [Lean 4.37.0-rc1](lean-toolchain) and [Mathlib 31ce06ea](lakefile.toml) with Mathlib and its dependencies on LEAN_PATH. [The runner](check.py) verifies the input bytes and builds in a fresh temporary folder with warnings as errors. Full verification adds leanexport, leanchecker and lean4lean. Each reader checks the same export. Allow several GiB of working memory for the full-size arithmetic.

```sh
python3 -B check.py --compile-only
python3 -B check.py
python3 -B arithmetic.py
python3 -B streams.py
python3 -B traces.py
node browser.cjs index.html
```

The [independent arithmetic](arithmetic.py) builds the centered polynomial in steps of two, verifies the band endpoints and checks the saved [word summaries](words.json). [The full-digit comparison](streams.py) requires 64-bit Linux with libgmp on the tested ABI. It uses integer square root with remainder and counts overlapping runs by successive one-place shifts. Each digest covers the shortest unsigned big-endian representation of its scaled integer. The [Lean excerpt program](Peek.lean) and [comparison runner](traces.py) rebuild and compare 20 individual 96-bit windows plus lengths. [Browser tests](browser.cjs) require Playwright, Node and Chrome. The HTML file is self-contained. These auxiliary programs are outside the proof imports.

## Unresolved

The two checked words and the theorem about the infinite tail have different scopes. We can now describe a necessary future pattern very precisely. Its impossibility at every depth remains open.
