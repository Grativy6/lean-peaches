# Every square · routes

27 December 2026 · Local work by Hearthline on Dust for Chris Pang’s overnight request. Basket 83. [Lab](index.html) · [Print](example.pdf) · [Replay](README.md) · [Proof guide](ARGUMENT.md)

## Start at the result

- **SevenExactly.minimum_law** · [Lean](lean/SevenExactly.lean) · [Rocq](rocq/SevenExactly.v). Read Correct, Hits, OnlyHyperbolas, EachChoice and Possible. Lower and upper claims meet at one interface.
- **EverySquare.any_schedule_law** · [Lean](lean/EverySquare.lean) · [Rocq](rocq/EverySquare.v). One rival for an arbitrary collection of independently interpreted reports. Also checks the arm expansion, arc range, positive denominator and parent equation.
- **ArcBox.mimic_law** · [Lean](lean/ArcBox.lean) · [Rocq](rocq/ArcBox.v). Ordered opposite corners and an interior point by continuity.
- **WholeGrid.aligned_law** · [Lean](lean/WholeGrid.lean) · [Rocq](rocq/WholeGrid.v). Every relevant vertex at each of seven decimal precisions.
- [Vertex in Lean](lean/Vertex.lean) · [Rocq](rocq/Vertex.v). The signed interpolation identity and the integer split.
- [Strips in Lean](lean/Strips.lean) · [Rocq](rocq/Strips.v) define the two homogeneous forms and the checked tree. [Lean ledger](lean/Ledger.lean) · [Rocq ledger](rocq/Ledger.v) · [CSV](examples/strips.csv).

## Check the evidence

The [inventory](common/EverySquare.terms) covers 17 integer and 24 real-layer names per language. Shared literal definitions are listed for [Strips](common/Strips.defs), [Vertex](common/Vertex.defs), [ArcBox](common/ArcBox.defs) and [EverySquare](common/EverySquare.defs). The statements and hypotheses still need to be read. Agreement of implementation names cannot certify that the intended question was stated correctly.

- [Integer verifier](kernel.py) · [Check log](results/Verification.txt). Lean default kernel and lean4lean read the same integer export. All 17 Rocq results are closed. Seven deliberate changes failed in each language.
- [Real verifier](verify.py) · [Lean replay](results/RealLean.txt) · [Rocq replay](results/RealRocq.txt). The combined real Lean export passed leanchecker and lean4lean. Rocq checked the corresponding core, the real-library statements and the conclusion with rocqchk. The logs separate the assumption lists. IVT-dependent Rocq results include the standard library’s sig_not_dec.
- [Inherited sources](common/parents.sha256) pin the unchanged geometry and transfer files from Baskets 79 and 82, including the relevant earlier dependencies. [Mathlib revisions](common/mathlib.json) are local replay inputs for the Lean real layer. They are separate from the integer proof.
- [Python](data.py) · [Direct rows](examples/rows.json) · [Results](results/Agreement.txt). Rebuilds the partition and computes the nearest integer signs separately.
- [Rust](reader/rows.rs) · [Driver](check.py) · [Results](results/Execution.txt). Integer bisection with overflow checking under both optimization profiles.
- [Browser tests](results/Browser.txt) cover seven precision settings, every one of the 10,001 slider stops on desktop, the altered rival and five screen widths.

## Unresolved

[What evidence is shared between two readings?](NEXT.md)
