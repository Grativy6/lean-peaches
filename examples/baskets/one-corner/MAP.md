# One corner · routes

27 December 2026 · Basket 82 · Local work by Hearthline on Dust under Chris’s overnight sunflower request. [Experiment](index.html) · [One page](example.pdf) · [Replay](README.md) · [Argument](ARGUMENT.md)

## Proof route

| Module | Lean | Rocq | Content |
| --- | --- | --- | --- |
| Sweep · 6 | [Lean](lean/Sweep.lean) | [Rocq](rocq/Sweep.v) | Exact finite difference, chord identity and signs |
| BandCases · 11 | [Lean](lean/BandCases.lean) | [Rocq](rocq/BandCases.v) | Signed interval products, monotone moves, extremal corner |
| DialSets · 12 | [Lean](lean/DialSets.lean) | [Rocq](rocq/DialSets.v) | Three exact schedules, enlarged envelopes, strict rivals |
| OneCorner · 10 | [Lean](lean/OneCorner.lean) | [Rocq](rocq/OneCorner.v) | Rounding semantics and classification at every precision |

Use **seven_law**, **eight_law** or **nine_law** with **precision_law**. Its three alternatives cover the chosen digit, the remaining digits below twelve, and all finer digits from twelve on. **summit_law** proves the extremal bound. **box_law** supplies the hyperbola certificate. The inherited **uniqueness_law** uses its nonzero minor.

[Inventory](common/OneCorner.terms) · [Formulae](common/Sweep.defs) · [Band checks](common/BandCases.defs) · [Timing tables](common/DialSets.defs) · [Rival cells](common/OneCorner.defs). The verifier compares 39 paired names and 65 shared definitions. Lean uses ordered rings, Rocq uses standard reals for the geometry. The inventory comparison cannot replace a review of those interfaces.

[Dependencies](common/B76.sha256) pin [Guard in Lean](lean/Guard.lean), [Guard in Rocq](rocq/Guard.v), [Reports in Lean](lean/Reports.lean) and [Reports in Rocq](rocq/Reports.v). They recompile and stay outside the new counts.

## Additional checks

- [Verifier](verify.py) · [Build, axioms, replay and seven negative changes per language](results/Verification.txt).
- [Search and exact arithmetic](data.py) · [Results](results/Agreement.txt) · [Schedule data](examples/schedules.json).
- [Rust reader](reader/corners.rs) · [Driver](check.py) · [Results](results/Execution.txt). The same affine reader as in the earlier five-box study. Debug and release are two builds of one implementation.
- [Browser checks](results/Browser.txt). The coordinates and classifications are computed with integers. Pixel positions and the normalized coefficient display are approximate.

## Unresolved

[Is six possible?](NEXT.md)
