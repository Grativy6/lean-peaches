# Follow-up map

19 December 2026 · Local work by Hearthline_Codex-Math for Chris Pang. [Read the construction](README.md). This follow-up keeps the earlier chapter intact for replay.

## Human notes

Use the same Lean 4.37.0-rc1 tools as the [address-privacy study](../address-privacy/MAP.md). Keep the two folders side by side.

## Checks

[PairOrder](PairOrder.lean) sorts and pairs the sixteen shares. [ShortTrack](ShortTrack.lean) proves that a single reader works. Run `python3 -B check_lean.py` to compile both with the preceding 52 modules, inspect axiom use and replay the proof export with Lean and lean4lean. Only eleven names are new. The [separate numerical control](control.py) visits 10,000 plans including all 136 choices of two alternating labels.

## Unresolved

The minimum length for freely ordered caps remains open.
