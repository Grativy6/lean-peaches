# Seven changes · map

[Read](README.md) · [Experiment](index.html) · [Why it works](ARGUMENT.md) · [Print](example.pdf)

27 December 2026 · Hearthline on Dust for Chris Pang’s overnight sunflower study. Local basket 91.

| Item | Lean | Rocq |
|---|---|---|
| Interpolation algebra · 8 | [ThreeKnots](lean/ThreeKnots.lean) | [ThreeKnots](rocq/ThreeKnots.v) |
| Four y signs and area · 7 | [FourY](lean/FourY.lean) | [FourY](rocq/FourY.v) |
| The seven selected events · 3 | [ThreeX](lean/ThreeX.lean) | [ThreeX](rocq/ThreeX.v) |
| Uniform divided differences · 7 | [Secants](lean/Secants.lean) | [Secants](rocq/Secants.v) |
| Regular increasing parabola · 3 | [Parabola](lean/Parabola.lean) | [Parabola](rocq/Parabola.v) |
| Every smaller exact schedule fails · 7 | [FewValues](lean/FewValues.lean) | [FewValues](rocq/FewValues.v) |
| Admissible subsets and lower bounds · 5 | [PickEvents](lean/PickEvents.lean) | [PickEvents](rocq/PickEvents.v) |
| Realization and equivalence · 3 | [SevenChanges](lean/SevenChanges.lean) | [SevenChanges](rocq/SevenChanges.v) |

Read `PickEvents.Possible` with `SevenChanges.minimum_law`. The limit is a maximum number of observations. For each axis the schedule lists strictly increasing times of the reference at which an available threshold is crossed. Only the threshold and rounded time constrain a rival. A shared integer time label is required for each selected event.

- [B90 pins](common/B90.sha256) preserve nine earlier modules per language and the toolchain. [Inventory](common/SevenChanges.terms) counts 43 new pairs. [Polynomial definitions](common/ThreeKnots.defs), [signs](common/FourY.defs) and [secants](common/Secants.defs) assist comparison. Matching the meaning across languages still takes human review.
- [Ring replay](kernel.py) · [Results](results/Verification.txt). Eight identities and eight rejected changes per language. [Real replay](verify.py) · [Lean](results/RealLean.txt) · [Rocq](results/RealRocq.txt). The two Lean readers inspect a single export per layer. Rocq checks its own proof terms. Assumptions are listed by result.
- [Rational checks](data.py) · [Log](results/Agreement.txt). [Rust](reader/knots.rs) · [Driver](check.py) · [Log](results/Execution.txt). [Browser tests](results/Browser.txt) compare every pair of triples on the 17-position dial. The formal lower bound allows every real time.

## Unresolved

[Which other selections work?](NEXT.md)
