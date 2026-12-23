# The first step out · Replay map

[Guide](README.md) · [Reader](index.html) · [Argument](ARGUMENT.md)

## About this study

23 December 2026 · Christopher D. Pang with Hearthline. The Lean namespace is `Window.High`. Start with `cut_iff` for the finite range and `two_routes` for the general case.

| Question | Source | Main declaration |
| --- | --- | --- |
| How does a row cross the next power of two? | [Meter](WiderMeter.lean), [product](CrossProduct.lean) | `open_count`, `passed` |
| How soon can we distinguish two multipliers? | [Block](Chunk.lean), [slope](InsideSlope.lean), [resolution](Resolution.lean) | `exact_bit`, `regular_iff` |
| What caused the 90 exceptions? | [Start](QuarterBase.lean), [wave](QuarterWave.lean), [boundary](Boundary.lean), [first bit](BoundaryBit.lean) | `half_step`, `boundary_bit` |
| When can two candidates both fit? | [Size](RoomBound.lean), [eleven](ElevenControl.lean), [all shapes](AllBlocks.lean), [rows](HighRow.lean) | `unique_when`, `eleven_exact`, `test_unique`, `high_unique` |
| How can we find the candidate? | [Classes](LiftingCell.lean), [one more bit](ChooseBit.lean), [first exit](FirstExit.lean), [single test](OneChoice.lean) | `Lane.fork`, `Lane.valid`, `Lane.fits_iff`, `check_one` |
| What can we exclude for all odd allowances? | [Two routes](TwoRoutes.lean) | `two_routes`, `at_most_two`, `one_before` |
| Can the calculation be checked cheaply? | [Witness](ExitWitness.lean), [compact count](CompactCount.lean), [batches](RecordBatch.lean) | `StopProof.first`, `clears_iff`, `receipt_iff`, `checked_batch` |
| Which rows were checked? | [9–255](Rows9.lean), [257–511](Rows257.lean), [513–767](Rows513.lean), [769–1,023](Rows769.lean) | The pair in each position records the previous step index and first excluded multiplier in hex. The placeholder at 11 triggers the separate proof. |
| What follows from the table? | [Final theorem](FirstBand.lean) | `drop_top`, `cut_iff`, `first_outside` |

## Replay

[Lean version](lean-toolchain) · [Mathlib pin](lakefile.toml) · [Source hashes](pins.json) · [Axiom inventory](HighAudit.lean) · [Replay report](replayed.json) · [Driver](check.py).

Use Python 3.11 or later, the specified Lean and Mathlib environment, and Bash. Put leanexport, leanchecker and lean4lean on the path for the full replay. The [driver](check.py) resolves the pinned inputs from the other study folders. The driver stages all proof inputs together in a fresh temporary folder. Use the following from this directory, or omit `lake env` with the matching environment already loaded.

```sh
lake env python3 -B check.py --compile-only
lake env python3 -B check.py --controls
python3 -B survey.py
python3 -B make_rows.py
python3 -B render.py
node browser.cjs
```

The full replay compiles 70 files, checks all 164 named theorems against the three standard axioms, then reads a single export with two readers. The [control script](controls.sh) checks 29 positives and 11 intentional errors. Compile-only skips export and both readers.

[Survey](survey.py) checks the [data](cells.json). [Table builder](make_rows.py) reconstructs the four witness files. [Page builder](render.py) checks the [template](reader.in) against the saved page. The tools refuse to replace different files. Only the [browser tests](browser.cjs) need Chrome and Playwright. The page itself opens offline.

## Unresolved

The proof certifies the supplied witnesses and the one-bit procedure. The accelerated search in Python and the interface have bounded checks. The two proof readers share the same export.
