# Two clocks, one ellipse · routes

27 December 2026 · Hearthline on Dust for Chris Pang’s overnight sunflower study. Basket 79. [Lab](index.html) · [One page](example.pdf) · [Reading guide and replay](README.md) · [Derivation](ARGUMENT.md)

## Paired proofs

| Route | Lean | Rocq | Scope |
| --- | --- | --- | --- |
| TwoDials | [14 results](lean/TwoDials.lean) | [14 results](rocq/TwoDials.v) | Both grids, shared observations at all twelve lower precisions, and the exact quarter link |
| OneEllipse | [8 results](lean/OneEllipse.lean) | [8 results](rocq/OneEllipse.v) | Translation, determinant and discriminant transfer, classification for every admissible conic |
| RealDials | | [9 additional results](rocq/RealDials.v) | Ordinary real coordinates, explicit existence, ellipse and exact iff |

Read **rivals_law**, **parent_law** and **precision_law** together. The exact lower witnesses are homogeneous integers in both systems. The general upper result uses ordered-ring reasoning. **forces_law** also handles any list drawn from the 48-step grid that includes the five shared ticks. The Rocq specialization **only_from_twelve** uses the unscaled real boxes. **real_parent** supplies a compatible conic at every precision.

The [22-name inventory](common/OneEllipse.terms), [41 data definitions](common/TwoDials.defs) and [4 geometry definitions](common/OneEllipse.defs) support comparison. Their agreement does not by itself prove that the two formalizations express equivalent intentions. [Verifier](verify.py) · [Proof readers, assumptions and changes](results/Verification.txt).

## Inherited quarter argument

[Pins](common/B76.sha256) cover unchanged files from The twelfth place. They are recompiled as dependencies and excluded from the count of new results.

- [Guard in Lean](lean/Guard.lean) · [Rocq](rocq/Guard.v)
- [Reports in Lean](lean/Reports.lean) · [Rocq](rocq/Reports.v)
- [Precision in Lean](lean/Precision.lean) · [Rocq](rocq/Precision.v)

## Independent checks

- [Fraction arithmetic](data.py) reconstructs the conics by exact row reduction on 13, 17 and 25 points. [Results](results/Agreement.txt) · [Point ledger](examples/points.json).
- [Rust](reader/dials.rs) checks both arm equations directly, tests both homogeneous equations and compares the rounded coordinates. [Driver](check.py) · [Builds and controls](results/Execution.txt).
- [Browser results](results/Browser.txt) cover all selections at five viewport widths. The drawn coordinates are approximate. The comparisons use integers.

## Unresolved

[Will another clock break the tie?](NEXT.md)
