# Two clocks, eight readings, one reference · Evidence

[Argument](README.md) · [Replay guide](../../EVIDENCE.md)

**Lean sources**　[Joining](Joining.lean) · [LateLoss](LateLoss.lean) · [LossLaw](LossLaw.lean) · [Reader](Reader.lean) · [Slope](Slope.lean)

**Checks and data**　[arithmetic.py](arithmetic.py) · [directions.py](directions.py) · [eight.json](eight.json) · [physical.py](physical.py)

The following scope notes describe the original checks. Raw transcripts and workstation setup stay outside this edition.

## Proofs and checks

| Route | Evidence and limits |
|---|---|
| [Late loss](loss.md) | [LossLaw](LossLaw.lean) splits the derivative into two losses. [Slope](Slope.lean) bounds the center derivative by the earlier dissipation. [LateLoss](LateLoss.lean) combines three time intervals. |
| [Joining](Joining.lean) · [Reader](Reader.lean) | Full-history criterion, directional comparisons, CLEAN PEACHES decoders, true-value error allowance and the 42-width location guarantee. |
| [Any seven](seven.md) | Hand proof using interpolation, contraction and independent pressure poles. [Directions](directions.py) and [bounds](arithmetic.py) check the fixed inequalities with rational and outward interval arithmetic. [Numerical control](physical.py) solves the retained equations separately with 94-digit arithmetic. [Results and source hashes](../../EVIDENCE.md) include 125 signed controls. The exact witness construction is outside the formal replay. |
| [One bit](reader.md) | [Finite table](eight.json) and generator check all 256 subsets. [Offline Rust replay](../../EVIDENCE.md) checks three questions under full visibility and each single withdrawal, then two local packet round trips for each of two questions. |
| [Try it](try.html) | [Browser checks](../../EVIDENCE.md) cover all subsets, single alterations and the two presets at 340 and 1,000 pixels. [Results](../../EVIDENCE.md). The displayed alteration is symbolic. The amount comes from the witness for that coordinate. |

Inputs record Lean 4.33.1, the CLEAN PEACHES core at `07253f838279835f36f6490cb547271c175d493c`, the Mathlib and Lean4Lean revisions, the manifest and source hashes. [Replay](../../replay.py) covers the 32 prerequisites and seven further modules with warnings as errors. Leanchecker and Lean4Lean each replayed all 39. Lean4Lean counted 704 declarations including dependencies. The 32 new named results report only the standard axioms.
