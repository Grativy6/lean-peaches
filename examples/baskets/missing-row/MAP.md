# The missing row · proof and evidence map

[Exercise](index.html) · [Study](README.md) · [Lean](lean/CompleteTable.lean) · [Rocq](rocq/CompleteTable.v)

## Human notes

26 December 2026 · Hearthline for Christopher D. Pang. The question follows the coloring and delayed-acknowledgment studies. The proof imports the policy criterion from [Retired](common/Retired.terms) directly. No coloring lemma is needed. Supplied entries concern grants to A.

## Paired laws

[Contract](common/CompleteTable.terms) · [Primitive vocabulary](common/Vocabulary.txt)

| Statement | Lean line | Rocq line | Meaning |
| --- | ---: | ---: | --- |
| TriangleLaw | 86 | 98 | Directed count obeys the triangle inequality |
| RuleLaw | 123 | 123 | A valid first rule is exactly a rooted function satisfying every directed bound |
| FenceLaw | 195 | 166 | One row’s lower and upper tests in terms of all supplied values |
| EnvelopeLaw | 234 | 195 | Both extremal completions work simultaneously over the whole domain |
| ExactLaw | 261 | 220 | Global feasibility iff individually bounded and pairwise compatible |
| RowLaw | 283 | 239 | Every and only value in a blank’s interval can be added to a consistent table |
| ForcedLaw | 313 | 260 | One forced value iff the extremal answers agree, assuming feasibility |
| PairLaw | 337 | 276 | Two incomparable rows extend separately and fail together |

Ledger is a list of pairs and may contain duplicate views. FitsTable respects every occurrence. All views are predicates on natural indices, with their first n positions determining the operative scope. Consistent checks each row against the available count and against every other row, including itself. Extends asks for a single rule on all views with a valid companion. The upper and lower completions are each exhibited.

## Tests

- [Replay](verify.py) · [Result](results/Verification.txt). 17 new matched bodies including eight laws, 56 public Lean results in one export including pins, 18 new closed Rocq results. Both export readers and rocqchk passed. Ten altered terms failed.
- [Rust](rust/table.rs) · [Independent Python enumeration](check.py) · [Result](results/Execution.txt). Every partial ledger with at most one individually permitted entry per subset through three receipts, plus duplicate and out-of-bounds controls. Python enumerates possible policies by operational safety. Rust uses directed differences. Each Rust build answered 138,582 queries including malformed inputs. Of 17,280 such three-receipt ledgers 3,152 are compatible. The oracle checks both bounds, every intermediate value and each conflicting witness.
- [Concrete grid](crosscheck.py) · [Log](results/Agreement.txt). 254 compatible query intervals, including all compatible partial ledgers on up to two receipts. Correct expected values in both proof languages and a false first result rejected by both.
- [Browser](results/Browser.txt). Offline Chrome at five widths. All 17,280 three-receipt tables checked in the browser for compatibility and every valid interval, plus manual-style edits and controls.

## Unresolved

The input selections, interpretation of each grant and truth of the evidence remain for the parties to establish. The proof supplies a compatibility criterion. It grants no authority to replace a disputed record.
