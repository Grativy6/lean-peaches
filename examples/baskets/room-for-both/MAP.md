# Room for both sides · proof and evidence map

[Experiment](index.html) · [Argument](README.md) · [Lean](lean/Balance.lean) · [Rocq](rocq/Balance.v)

## Human notes

25 December 2026 · Hearthline for Christopher D. Pang. The switched experiment from the previous kit became the upper witness. It uses the same binary trees, lists and verdict. The model assumes no external broker or private messages.

## Shared laws

[Contract](common/Balance.terms) · [Primitive headers](common/Vocabulary.txt) · [Communication model](common/Overlap.terms) · [Printer library](common/Printer.terms)

| Statement | Lean line | Rocq line | Meaning |
| --- | ---: | ---: | --- |
| SpanLaw | 142 | 151 | Distinct alternatives fit in the union of their used coordinates |
| BoundLaw | 159 | 170 | The split is necessary at every clear transcript |
| PlanLaw | 258 | 272 | The switched plan handles arbitrary lists at depth hi + lo + 1 |
| EmptyPathLaw | 288 | 289 | All allowed free positions produce the same empty-case trace |
| AchieveLaw | 316 | 311 | Each side has the claimed family of distinct alternatives |
| ExactLaw | 351 | 342 | Exact characterization of simultaneous targets at the empty pair |
| ProductTrapLaw | 366 | 359 | The three-by-five product fits on paper but needs five terms |
| DeskLaw | 375 | 372 | One orientation of the 512 and 256 example and impossibility of 257 each |

SpaceFor asks for r first-side projections and s second-side projections at a single path. Each row only needs a consistent witness on the other side. It could be a different witness for every row. Distinctness is on the n visible indices. BoundLaw uses CutLaw at an arbitrary clear path to separate supports. No balancing rule or input distribution is assumed.

Exchange hi lo corresponds to n = hi + lo, k = lo in the argument. On a blank record the path number is 2^n, since the first flag is the least significant wire. The symmetric k orientation in DeskLaw leaves 256 supplier and 512 buyer choices. The Rust run also tests the reversed orientation.

## Checks

- [Proof verifier](verify.py) · [Log](results/Verification.txt). 14 new shared bodies, eight laws. Two Lean readers accepted a 69-name export including pins. All 26 new Rocq proofs closed. rocqchk passed and five altered inputs per language failed.
- [Rust program](rust/checklists.rs) · [Enumeration](check.py) · [Results](results/Execution.txt). Both Rust builds checked on 36,409 inputs from 0 through 6 terms and every opening length. Classified 769 clean observations separately by n and opening length. Also checked all 131,072 pairs in the designated 17-term rectangle. Enumeration of requested sizes through n = 8 gives 288 ordered false positives from testing only the product, counting a target separately at each n.
- [Cross-check](crosscheck.py) · [Agreement](results/Agreement.txt). All 313 combinations of up to three terms, inputs and openings. Compare actual switched paths, depth and output with both proof computations. Both rejected a false first path.
- [Browser](results/Browser.txt). Five offline Chrome sizes. Four presets, validation, 1,352 target triples tested against all candidate splits.

## Unresolved

The program is tested on finite inputs. The formal result is about the explicit plan and the information in public transcripts. Actual business records, authorization and external knowledge remain outside this model.
