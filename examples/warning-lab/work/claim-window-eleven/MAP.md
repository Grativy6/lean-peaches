# Eleven swaps · Map

## About this study

22 December 2026 · Chris Pang asked Hearthline for an all-n Lean proof using the odd-limit stopping rule. [Argument](README.md) · [Lean declarations](ElevenSwaps.lean) · [Input pins](sources.json) · [Replay](check.py) · [Record](checked.json).

**eleven_test** instantiates the earlier general rule. **eleven_iff** proves uniqueness in both directions. **twenty_three_prices** proves the sharp width thresholds for arbitrary senders and receivers. **twelfth_swap** checks the running sender's warning. **at_twenty_three** and **square_at_twenty_three** read the result in the other direction.

Use Python 3.11 or later and [the pinned Lean toolchain](lean-toolchain). Run `python3 -B check.py --compile-only` from this directory. Omit the flag to check the proof export with leanchecker and lean4lean as well. The exported declarations share their statement and export step. Earlier inputs are shared across the study folders. No Mathlib dependency.

## Unresolved

The result is specific to the given fixed-width contract. A classification for all allowances remains open here.
