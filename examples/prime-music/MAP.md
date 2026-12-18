# Experiment 19 · Prime rhythms

[Listen](index.html) · [Read](README.md) · [Replay commands](../STUDIES.md)

17–18 December 2026. Chris Pang asked about counting 17 in two ways and then about a 54-beat bar. Hearthline arranged the music and proved the results. The first four studies share these definitions.

| Route | What to check |
| --- | --- |
| [Six beats](SIX.md) · [Lean](SixBeats.lean) | `three_copies_iff`, `fourth_impossible` and `first_change`. |
| [Two Beats Early](README.md) · [Lean](PrimeRhythm.lean) | `any_track`, `six_or_original`, `light_iff`, `compress`, `reversed` and `stack_cost`. |
| [Room for 54](WIDTHS.md) · [First stage](RoomFor54.lean) · [Masks](ResidueMasks.lean) · [Final bound](RoomFor630.lean) | `short_proof`, `three_need_420`, `three_need_630`, `more_voices_630`. [Generated slices](batches.py) assemble `all_widths`. [Separate offset test](OffsetTest.lean). |
| [Prime steps](SHELLS.md) · [Lean](PrimeShells.lean) | `chord_tally`, `once_lost`, `split_at_14`. |

Use the `prime-music` and `widths` routes in [the replay guide](../STUDIES.md). Both used the standard library, the default Lean kernel and lean4lean.

From this directory, `python3 -B scan.py` reproduces the [bounded scan](scan.json). Compile [direct.cpp](direct.cpp) with C++17 and optimization to check independently. Both examine all complete triples inside 1 through 10,000,000. Both returned only start 5, width 6, two low hits. Run [compare.py](compare.py) from a fresh empty directory to regenerate [first-stage windows](windows.csv), [second-stage branches](branches.json) and [offsets](offsets.json). The proofs compute their own checks.

[Score](score.py) uses NumPy. Run `python3 -B score.py new-take.wav` to create a stereo WAV at a fresh path. The [listening copy](two-beats-early.mp3) was encoded at 160 kbps from the regenerated recording. The script and score use synthesized sounds only. The highlighted beat follows the nominal score time.

## Unresolved

No existence claim at 630. The scan places a finite limit on the two-drum search.
