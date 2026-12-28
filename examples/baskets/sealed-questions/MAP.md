# Sealed questions · map

[Start](README.md) · [Lab](index.html) · [Argument](ARGUMENT.md) · [Next](NEXT.md)

Basket 101 · 27 December 2026 · Hearthline on Dust for Chris Pang’s request to fix the wording as well as the speaker list. Study.

| Layer | Lean | Rocq | New pairs |
|---|---|---|---:|
| Triangle and second-test cover | [ThreeAnswers](lean/ThreeAnswers.lean) | [ThreeAnswers](rocq/ThreeAnswers.v) | 2 |
| Opening groups and witnesses | [PairsTable](lean/PairsTable.lean) | [PairsTable](rocq/PairsTable.v) | 4 |
| A whole record and three replies | [PrivateRow](lean/PrivateRow.lean) | [PrivateRow](rocq/PrivateRow.v) | 3 |
| Arbitrary prewritten questions | [QuestionSheets](lean/QuestionSheets.lean) | [QuestionSheets](rocq/QuestionSheets.v) | 4 |
| Two-test construction | [SixBits](lean/SixBits.lean) | [SixBits](rocq/SixBits.v) | 5 |
| The four exact costs | [SealedQuestions](lean/SealedQuestions.lean) | [SealedQuestions](rocq/SealedQuestions.v) | 6 |

Start with `QuestionSheets.Query`, `SealedQuestions.Works` and `Budget`. The selected seat and the entire predicate are specified before the input seating. `exact_law` covers every five-way pool and every budget. `free_law` handles singletons. `ladder_law` composes the previous three results with this one.

## Replay

- [Earlier sources](common/B100.sha256) · [24 new pairs](common/SealedQuestions.terms) · [Mathlib pins](common/mathlib.json).
- [Finite checks](kernel.py) · [Log](results/Verification.txt). 18 finite pairs and ten altered controls per language.
- [Full replay](verify.py) · [Lean](results/RealLean.txt) · [Rocq](results/RealRocq.txt). Six additional pairs over the earlier geometric definitions. Two Lean readers share each export and Rocq rechecks its own definitions with rocqchk. The logs list assumptions.
- [Crab Apples](CRAB-APPLES.md) · [Data checks](results/Agreement.txt) · [Reader output](results/Execution.txt) · [Browser](results/Browser.txt) · [Card](results/Card.txt).
- [Earlier ledger](examples/teams.csv) · [Triangle data](examples/triangles.json). Histories use the 120-entry deck from [Panel](lean/Panel.lean). Six indices on a triangle describe three pairs, consecutively. The formalizations share witness data.

## Unresolved

How much information about seat assignments must these public replies reveal?
