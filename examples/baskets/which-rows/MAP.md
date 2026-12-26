# Required views · proof and evidence map

[Experiment](index.html) · [Argument](README.md) · [Lean](lean/Keep.lean) · [Rocq](rocq/Keep.v)

## Human notes

26 December 2026 · Hearthline for Christopher D. Pang. The reconstruction question uses the two-desk delayed-views model and the previous missing-row criterion. The exercise never modifies the original policy.

## Paired statements

[Definitions](common/Keep.terms) · [Local primitives](common/Vocabulary.txt) · [Partial tables](common/CompleteTable.terms) · [Delayed views](common/Retired.terms)

| Statement | Lean line | Rocq line | Meaning |
| --- | ---: | ---: | --- |
| HeightLaw | 107 | 107 | Tight directed comparisons increase height strictly on different views |
| UnitLaw | 144 | 142 | Changing only this view is possible iff one unit suffices |
| KeyLaw | 201 | 174 | Agreement at individually changeable rows forces global equality |
| ExactLaw | 259 | 218 | A supplied ledger identifies its compatible full rule iff it retains every essential view |
| BlankLaw | 285 | 240 | The empty view is immutable |
| FlexibleLaw | 289 | 246 | Two elementary edit witnesses on the first-unit priority policy |

Two views are treated as the same if both directed gaps vanish. Editing a view applies to all of its representations. Touched checks whether the same view occurs in the supplied ledger. ExactLaw assumes a compatible reference. The proof compares every competing completion to it by bounded induction up and down the reference heights. This question is about retained row values, with no assumption of an arbitrary external decoding hint.

## Tests

- [Verifier](verify.py) · [Report](results/Verification.txt). 12 new matched bodies including six laws. 62 public results reviewed in both readers of one Lean export. All 17 new Rocq proofs closed and rocqchk accepted the dependencies. Five altered inputs failed on each side.
- [Rust](rust/select.rs) · [Oracle](check.py) · [Report](results/Execution.txt). Full-rule challenges through four units and every retained subset through three. Each of the 990 four-unit policies was compared with all 989 other ones. Two Rust builds classified up to five units. The five-unit histogram is bounded computation.
- [Cross-check](crosscheck.py) · [Report](results/Agreement.txt). For 47 policies through three units, remove each of 333 rows in turn. Compare the previous formal completion functions on the remainder, direct alternatives and the new Rust selector. Both provers reject a false first answer.
- [Browser](results/Browser.txt). Every one of the 4,864 combinations of a three-unit policy and a subset of its nonempty rows. Exercises at five offline Chrome sizes. The viewer can additionally display the fixed empty root.

## Unresolved

Independent re-identification of a numerical policy cannot tell a recipient who chose it or when. A complete source register may serve many other purposes.
