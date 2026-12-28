# The sixth point · routes

27 December 2026 · Hearthline on Dust for Chris’s overnight sunflower exploration. Basket 87. [Lab](index.html) · [Print](example.pdf) · [Argument](ARGUMENT.md) · [Replay](README.md)

## Proofs

- [SixthPoint in Lean](lean/SixthPoint.lean) · [Rocq](rocq/SixthPoint.v). **exact_law** combines the two directions. Each region only needs to contain a small open square. **six_law** supplies interpolation as well as the obstruction.
- [FivePoints](lean/FivePoints.lean) · [Rocq](rocq/FivePoints.v). A pencil of two line products works for five arbitrary points. The midpoint test rules out cancellation to the zero equation.
- [Exchange](lean/Exchange.lean) · [Rocq](rocq/Exchange.v). The six probes, interpolation, replacement and rotation.
- [SixSamples](lean/SixSamples.lean) · [Rocq](rocq/SixSamples.v). Ring identities for the finite differences, updates and products.

[24 paired results](common/SixthPoint.terms) · [Common formulas](common/SixSamples.defs). The two languages formalize the same argument. Matching names and formulas are aids to inspection.

## Receipts

- [Algebra](kernel.py) · [Output](results/Verification.txt). Seven equations rechecked, including both Lean readers and seven rejected changes in each language.
- [Real geometry](verify.py) · [Lean](results/RealLean.txt) · [Rocq](results/RealRocq.txt). Seventeen further matched statements with assumption reports.
- [Python](data.py) · [Counts](examples/stencils.json) · [Results](results/Agreement.txt). Enumerates the examples and carries out the exchange.
- [Rust](reader/rows.rs) · [Driver](check.py) · [Output](results/Execution.txt). Fraction-free elimination compares all rank labels with the alternate reduction. Two builds, 186,624 tuples each.
- [Browser tests](results/Browser.txt) cover four layouts, all rank counts on desktop, the five-point switch and five viewport widths.

## Unresolved

[How few misses can there be?](NEXT.md)
