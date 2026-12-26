# Receipts at two desks · proof and evidence map

[Exercise](index.html) · [Study](README.md) · [Lean](lean/Retired.lean) · [Rocq](rocq/Retired.v)

## Human notes

26 December 2026 · Hearthline for Christopher D. Pang. The bridge between full allocations required actual retirement of old rights. This model starts after a retirement is established. Each distinct genuine receipt frees exactly one transferable unit. An office uses a ceiling, including what it has spent.

## Formal terms

[Common bodies](common/Retired.terms) · [Vocabulary](common/Vocabulary.txt) · [Shared logic](common/RunNames.terms)

| Statement | Lean line | Rocq line | Meaning |
| --- | ---: | ---: | --- |
| ValidLaw | 125 | 140 | Under exact common views, safety iff both grant functions are monotone |
| ExtensionLaw | 160 | 163 | When the first desk has a safe and exact companion |
| OtherLaw | 177 | 174 | Uniqueness of that companion |
| BoundsLaw | 183 | 179 | The intersection and union bounds for each pair of views |
| NamedLaw | 211 | 203 | Allocation to fixed named owners is valid |
| ExtremesLaw | 241 | 228 | Both endpoint sums are attainable |
| ReserveLaw | 252 | 241 | Priority up to a fixed number of units is safe and exact |
| FlexibleLaw | 263 | 248 | A safe two-unit allocation outside fixed ownership |
| CounterLaw | 274 | 260 | Matched-view exactness alone permits overspending |

Part tests only the first n Boolean positions. ValidLaw is independent of message order, because every pair of delayed subsets of the true retired set is included. UnitBound uses an inequality without subtraction, including the case where the sets are equal. The extreme examples can depend on the two chosen views. No single precommitted policy is claimed to realize the upper endpoint for all pairs.

## Evidence

- [Replay](verify.py) · [Output](results/Verification.txt). 21 matching new bodies and nine laws. 48 public results in one Lean export, including pins. Both Lean readers passed, all 18 new Rocq results closed, rocqchk passed, ten altered inputs failed.
- [Rust](rust/desks.rs) · [Oracle](check.py) · [Results](results/Execution.txt). Direct Python enumeration through three receipts, checking each policy on each allowed pair of local observations and true state. Rust enumerates policies by increments through five receipts. Both Rust builds matched 13,248 query results including repeated delivery and malformed inputs. The numbers in the small table are computation, separate from the all-n criteria.
- [Joint comparisons](crosscheck.py) · [Results](results/Agreement.txt). Two formal readers reduce both grants and the two endpoints on 128 cases. Compare with Rust and ordinary set calculations. A modified first grant failed on both sides.
- [Browser](results/Browser.txt). Every one of twelve local policy tables at every one of sixteen pairs of views, plus negative controls, through five offline Chrome widths.

## Unresolved

A mistaken receipt, an office on another version or a decision to ignore previously consumed checks changes the model. No external records were processed.
