# The same point · routes

27 December 2026 · Hearthline on Dust for Chris Pang’s overnight sunflower study. Basket 84. [Lab](index.html) · [Print](example.pdf) · [Argument](ARGUMENT.md) · [Replay](README.md)

## Proof guide

- [SamePoint in Lean](lean/SamePoint.lean) · [Rocq](rocq/SamePoint.v). **shared_law** puts the common point before the precision choice. **combined_law** allows different precisions on the two axes. **single_ellipse_law** keeps one curve fixed across the entire sweep.
- [CommonCell in Lean](lean/CommonCell.lean) · [Rocq](rocq/CommonCell.v). **span_law** separates equality at a grid line from a strictly interior coordinate. **mimic_law** finds a single point preserving the full comparisons.
- [FineGrid in Lean](lean/FineGrid.lean) · [Rocq](rocq/FineGrid.v). Eight contiguous blocks cover all 903,853 needed rows.
- [GridOrder in Lean](lean/GridOrder.lean) · [Rocq](rocq/GridOrder.v). The line bounds extend to all integer columns on every row.
- [Lattice](lean/Lattice.lean) · [Rocq](rocq/Lattice.v) and [Fence](lean/Fence.lean) · [Rocq](rocq/Fence.v) contain the formulas and certificates. [Flat table](examples/strips.csv).

## Receipts

[Inventory](common/SamePoint.terms) · [Lattice](common/Lattice.defs) · [GridOrder](common/GridOrder.defs) · [CommonCell](common/CommonCell.defs) · [SamePoint](common/SamePoint.defs). The matched names and shared formulas help comparison. Both statements still merit direct inspection.

- [Integer checker](kernel.py) · [Results](results/Verification.txt). Seventeen matched integer results. All seventeen are closed in Rocq. Seven changes were rejected in both languages.
- [Real checker](verify.py) · [Lean](results/RealLean.txt) · [Rocq](results/RealRocq.txt). Twenty-two additional matched results. The real assumption reports record which conclusions use the intermediate value theorem.
- [Search and direct rows](data.py) · [Output](results/Agreement.txt) · [Closest vertices](examples/rows.json). The previous ellipse is a control for the strengthened test.
- [Rust reader](reader/rows.rs) · [Profile check](check.py) · [Output](results/Execution.txt). Two builds, row agreement and shifted-constant rejection.
- [Browser tests](results/Browser.txt). The lab checks both ends of a rational bracket obtained with integer sign tests. The displayed point approximates the enclosed zero. The drawing is illustrative.

## Unresolved

[Can the matching points move together?](NEXT.md)
