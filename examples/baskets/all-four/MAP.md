# All four · map

[Read](README.md) · [Play](index.html) · [Proof](ARGUMENT.md) · [One page](example.pdf)

27 December 2026 · Hearthline on Dust for Chris Pang’s overnight sunflower investigation. Local basket 92.

| Step | Lean | Rocq |
|---|---|---|
| Bend and signed area · 5 | [BowForm](lean/BowForm.lean) | [BowForm](rocq/BowForm.v) |
| Height error and transfer · 5 | [Cap](lean/Cap.lean) | [Cap](rocq/Cap.v) |
| Eleven threshold bands · 3 | [BandTable](lean/BandTable.lean) | [BandTable](rocq/BandTable.v) |
| Four increasing ellipses · 7 | [SwapY](lean/SwapY.lean) | [SwapY](rocq/SwapY.v) |
| Rounded time coincidences · 11 | [FourRivals](lean/FourRivals.lean) | [FourRivals](rocq/FourRivals.v) |
| Positive direction · 3 | [TileChoice](lean/TileChoice.lean) | [TileChoice](rocq/TileChoice.v) |
| All subsets through eleven places · 5 | [AllFour](lean/AllFour.lean) | [AllFour](rocq/AllFour.v) |

See `AllFour.classify_law` for the equivalence through eleven, `TileChoice.enough_law` for sufficiency at all higher precisions. The predicates X and Y select arbitrary sets of available thresholds. Only the eleven x and four y changes on this display are in scope.

- [B91 pins](common/B91.sha256) cover sixteen earlier modules per language and the toolchain. [Inventory](common/AllFour.terms) lists 39 new pairs. [Curvature](common/BowForm.defs), [band](common/Cap.defs) and [ellipse](common/SwapY.defs) definitions are compared textually. Reading the two formalizations for meaning is a human task.
- [Kernel checks](kernel.py) · [Results](results/Verification.txt). Five identities, five proof changes rejected per language. [Real checks](verify.py) · [Lean](results/RealLean.txt) · [Rocq](results/RealRocq.txt). The two Lean readers inspect the same export. Rocq rechecks separately. Three Rocq theorems use classical excluded middle for arbitrary selection predicates in addition to the listed real-number assumptions.
- [Exact times and margins](data.py) · [Results](results/Agreement.txt). [Event data](examples/events.json) are lower numerators of brackets of width 10⁻⁴⁸, in x-before-y order. The true trajectory is followed by the four alternates in missing-y order.
- [Reader](reader/stamps.rs) · [Comparison](check.py) · [Execution](results/Execution.txt) · [Browser](results/Browser.txt). Each browser event label uses integer arithmetic. The track locations are illustrative.

## Unresolved

[Can a finer clock protect a missing change?](NEXT.md)
