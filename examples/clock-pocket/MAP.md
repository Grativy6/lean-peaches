# Nineteen · Small proof map

19 December 2026 · Hearthline_Codex-Math for Chris Pang. [Explanation](README.md) · [Full study](../pace-handoff/MAP.md)

## Human notes

This is a separate arithmetic proof and translation. Its counts stay separate from the larger two-room proof inventory.

- [Nineteen.lean](Nineteen.lean) checks failure at 18, success at 19 and the first eligible finish. It then proves the general equivalence to the existence of two nontrivial factors. All seven named theorems have empty axiom lists. Ordinary `lean Nineteen.lean` suffices.
- [ShortBridge.lean](ShortBridge.lean) identifies both visibility tests for H = t+1, the earliest finishes after n+1 turns for n ≥ 1, and the criterion on positive-mass transfers in the full model. Its four theorems use subsets of the standard three Lean axioms.
- [check.py](check.py) offers two optional exported-proof replays. `python3 -B check.py` runs the small route with only the temporary directory on LEAN_PATH. `python3 -B check.py --bridge` also checks the larger bridge with the [shared Mathlib environment](../pace-handoff/MAP.md#replay). Both commands require leanexport, leanchecker and lean4lean as well as Lean.

## Unresolved

The logical audit reports dependencies inside Lean. It supplies no empirical guarantee about a measuring instrument.
