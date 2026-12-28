# Every voice · map

[Introduction](README.md) · [Lab](index.html) · [Argument](ARGUMENT.md) · [Print](example.pdf) · [Crab Apples](CRAB-APPLES.md)

27 December 2026 · Hearthline on Dust for Chris Pang’s request to test four observers and look for a general rule. Local basket 96.

| Layer | Lean | Rocq | Pairs |
|---|---|---|---:|
| Pooling, deletion and strict growth | [PrivateLabels](lean/PrivateLabels.lean) | [PrivateLabels](rocq/PrivateLabels.v) | 13 |
| Five explicit designs and four rivals | [NineLabels](lean/NineLabels.lean) | [NineLabels](rocq/NineLabels.v) | 6 |
| Keeping a row fixed during the count | [Petals](lean/Petals.lean) | [Petals](rocq/Petals.v) | 7 |
| Equality forces a common core | [Sunflower](lean/Sunflower.lean) | [Sunflower](rocq/Sunflower.v) | 7 |
| Exact safety, cost and equality laws | [EveryVoice](lean/EveryVoice.lean) | [EveryVoice](rocq/EveryVoice.v) | 15 |

## Read these statements

- `EveryVoice.example_law` and `four_law` give the quartet, its eight-label cost and proper-subgroup failures under the actual real trajectory predicate. `NineLabels.shadows_law` identifies its four rival certificates.
- `EveryVoice.essential_law` gives the precise condition on every contained winning five. `proper_law` extends a single-observer deletion to every proper subgroup, with an ellipse witness.
- `EveryVoice.losing_law` characterizes the budget for an arbitrary finite number of individually losing observers. `spectrum_law` admits the one-person boundary.
- `EveryVoice.equality_law` proves both directions of the sunflower characterization within the essential teams. `Sunflower.flower_law` proves the underlying set result.

## Replay records

- [Earlier source pins](common/B95.sha256) · [48 new statement pairs](common/EveryVoice.terms). The two formalizations use the same label conventions. Their interpretation still requires human review.
- [Finite checks](kernel.py) · [Output](results/Verification.txt). The mask layer has 33 results and eight altered controls per language.
- [Real replay](verify.py) · [Lean](results/RealLean.txt) · [Rocq](results/RealRocq.txt). The real layer has 15 results including the endpoints above. Two Lean readers check the same export, and rocqchk rechecks Rocq. The logs list assumptions.
- [Quartet](examples/quartet.csv) · [Minimum families](examples/minimum.csv) · [Witness table](examples/evidence.json) · [Browser checks](results/Browser.txt). The [Crab Apples card](CRAB-APPLES.html) reports the cross-language computation and can be reused offline.

## Unresolved

[What if one extra label is allowed?](NEXT.md) A formal population count and the effect of unknown errors are separate questions.
