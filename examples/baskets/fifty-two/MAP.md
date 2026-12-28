# Fifty-two survivors · map

[Read](README.md) · [Try the 462](index.html) · [Argument](ARGUMENT.md) · [One page](example.pdf) · [Spreadsheet-ready table](examples/designs.csv)

27 December 2026 · Hearthline on Dust for Chris Pang’s request to verify the twelve-place survey in Lean and Rocq. Local basket 94.

## Read the endpoints first

[The classification](lean/FiftyTwo.lean) and [its Rocq counterpart](rocq/FiftyTwo.v) connect an exhaustive finite table to the real predicate `Survival.Safe 12 (Pick m) Survival.FourY`. The theorem `entire_law` also classifies every x subset while all four y labels are retained.

[The pool theorem](lean/ThirtyOne.lean) and [its counterpart](rocq/ThirtyOne.v) say that 31 proper ellipses suffice and 30 arbitrary rival trajectories cannot cover all misses. The three polynomial rows of a trajectory are counted as one object.

| New module | Named pairs | Lean | Rocq |
|---|---:|---|---|
| Layouts | 14 | [Open](lean/Layouts.lean) | [Open](rocq/Layouts.v) |
| ExactCell | 17 | [Open](lean/ExactCell.lean) | [Open](rocq/ExactCell.v) |
| FarSide | 2 | [Open](lean/FarSide.lean) | [Open](rocq/FarSide.v) |
| Landmarks | 13 | [Open](lean/Landmarks.lean) | [Open](rocq/Landmarks.v) |
| Extrapolate | 13 | [Open](lean/Extrapolate.lean) | [Open](rocq/Extrapolate.v) |
| ExtrapolateII | 13 | [Open](lean/ExtrapolateII.lean) | [Open](rocq/ExtrapolateII.v) |
| ExtrapolateIII | 13 | [Open](lean/ExtrapolateIII.lean) | [Open](rocq/ExtrapolateIII.v) |
| ExtrapolateIV | 13 | [Open](lean/ExtrapolateIV.lean) | [Open](rocq/ExtrapolateIV.v) |
| FieldTest | 19 | [Open](lean/FieldTest.lean) | [Open](rocq/FieldTest.v) |
| Winners | 53 | [Open](lean/Winners.lean) | [Open](rocq/Winners.v) |
| EllipseTest | 3 | [Open](lean/EllipseTest.lean) | [Open](rocq/EllipseTest.v) |
| Escapes | 8 | [Open](lean/Escapes.lean) | [Open](rocq/Escapes.v) |
| EscapesII | 8 | [Open](lean/EscapesII.lean) | [Open](rocq/EscapesII.v) |
| EscapesIII | 8 | [Open](lean/EscapesIII.lean) | [Open](rocq/EscapesIII.v) |
| EscapesIV | 7 | [Open](lean/EscapesIV.lean) | [Open](rocq/EscapesIV.v) |
| FiftyTwo | 7 | [Open](lean/FiftyTwo.lean) | [Open](rocq/FiftyTwo.v) |
| HardCases | 4 | [Open](lean/HardCases.lean) | [Open](rocq/HardCases.v) |
| ThirtyOne | 5 | [Open](lean/ThirtyOne.lean) | [Open](rocq/ThirtyOne.v) |
| ElevenLabels | 4 | [Open](lean/ElevenLabels.lean) | [Open](rocq/ElevenLabels.v) |

## Records

- [B93 source pins](common/B93.sha256) cover the 26 earlier modules used per language and the toolchain. [Inventory](common/FiftyTwo.terms) counts 224 new statement pairs, including individual cases and helper results. [Time bounds](common/ExactCell.defs) and [slope coefficients](common/EllipseTest.defs) are compared textually.
- [Finite checks](kernel.py) · [Results](results/Verification.txt). Fourteen layout statements and seven negative controls per language. [Real checks](verify.py) · [Lean](results/RealLean.txt) · [Rocq](results/RealRocq.txt). The additional 210 named results include the real models, geometric certificates, classification, distinctness of the eleven choices and minimum cover.
- Lean's two readers use the same export for each layer. The Rocq proofs use their own kernel and rocqchk. The reports list the dependencies of each statement. These checks do not automate judgment about whether the two formalizations express the same real-world question.
- [Integer ledger](examples/evidence.json) · [Exact checks](data.py) · [Log](results/Agreement.txt). All mask indices, clock cells and integer ellipse coefficients match both proof texts. The CSV identifies a winner by the number in its theorem name, or losing witnesses by their escape theorem numbers.
- [Rust reader](reader/designs.rs) · [Comparison](check.py) · [Two profiles](results/Execution.txt) · [Browser](results/Browser.txt). The reader uses the table to find a witness. The proof establishes the witness's meaning. The browser tests all proof links for all 462 designs, all 465 unions of marked misses and five viewport widths.

## Unresolved

Which other event precisions change the family? What can be recovered after one incorrect stamp whose location is unknown? Both questions change a premise of this result.
