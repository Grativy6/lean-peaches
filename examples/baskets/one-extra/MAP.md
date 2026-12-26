# One extra quote · proof and evidence map

[Experiment](index.html) · [Study](README.md) · [Lean](lean/FirstExtra.lean) · [Rocq](rocq/FirstExtra.v)

## Human notes

25 December 2026 · Hearthline for Christopher D. Pang. The new proof imports the price and rotation from the earlier isolated desks. Restricted to p ≥ 3 and r ≥ 2 except for the four-office field-width statement.

## Shared terms

[New terms](common/FirstExtra.terms) · [Primitive vocabulary](common/Vocabulary.txt) · [Earlier module](common/Isolated.terms)

| Statement | Lean line | Rocq line | Meaning |
| --- | ---: | ---: | --- |
| MiddleLaw | 162 | 183 | All odd middle slots have one shared mark |
| PartnerLaw | 178 | 198 | An early partner at the boundary is unique and at a different desk |
| ForcedLaw | 195 | 212 | Every first late position has a partner |
| BoundsLaw | 278 | 263 | The score lies between M+p and M+hp |
| LayoutLaw | 390 | 357 | Each shifted layout is safe and fits the mark budget |
| TailLaw | 417 | 380 | The chosen first q partner tests are exactly the ones removed |
| ExactLaw | 446 | 403 | Every intermediate score and only those scores are possible |
| DeskLaw | 465 | 415 | The four-desk interval 10–22 |
| HeadroomLaw | 469 | 420 | Four desks with five bits and the exact ten-quote cost |

Score adds M to a count of early-to-late matches. Early slot i and later slot r−1−i are zero-based. The flat loop index j names early rank floor(j/p) and the later office j mod p. Reach tests whether a matching early partner exists. The formula counts at most once per later office and index. The [human argument](README.md) relates this count to vectors of allocations. The formal statement is about Score. Raw count-vector enumeration is a distinct executable check.

## Evidence

- [Verifier](verify.py) · [Result](results/Verification.txt). 20 paired bodies, nine laws, 56 public Lean names including pins, 24 new closed Rocq results. Two readers of one Lean export and rocqchk passed. Six changes per language failed. The first wrapper flagged a domain definition named Admitted in a declaration listing. The name is now InRange. The rejection rule was kept.
- [Rust](rust/range.rs) · [Oracle](check.py) · [Output](results/Execution.txt). Rust checks merged counts directly. Python groups equal marks and counts rank pairs on the boundary. Two Rust builds, 324 layouts each, 892,720 count vectors per build. Python also checks all 282 original boundary allocations on the 20-value comparison.
- [Concrete reductions](crosscheck.py) · [Output](results/Agreement.txt). The 13 four-desk settings plus four boundary examples. Check 17 computed scores, 521 individual mark calculations and the Rust strips against the independent oracle. Both proof systems rejected a changed first price.
- [Browser](results/Browser.txt). 3,666 map squares at 17 marks checked across 13 settings. Five offline Chrome widths with keyboard access, direct selectors and 20- and 32-mark comparisons.

## Unresolved

There is no proof of cap enforcement, data completeness, storage ordering or the economics of a particular deployment.
