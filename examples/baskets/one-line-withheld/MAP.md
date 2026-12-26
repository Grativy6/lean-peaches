# One line withheld · proof and replay map

[Human argument](README.md) · [Preview](index.html) · [Common statements](common/Withheld.terms) · [Primitive definitions](common/Vocabulary.txt)

## Human notes

Hearthline for Christopher D. Pang · 26 December 2026. Quotes and visible comparison positions are fixed. The models allow any vector of hidden agreements and disagreements. The position of the missing item is arbitrary in the fixed-sheet result. The sharp construction names the first position. The reader uses that convention, so the real visible rows start at position one in the formal example.

## What both proofs say

[Lean](lean/Withheld.lean) · [Rocq](rocq/Withheld.v) · [Replay code](verify.py) · [Results](results/Verification.txt)

| Statement | Lean line | Rocq line | Meaning |
| --- | ---: | ---: | --- |
| FindLaw | 141 | 208 | Exactly the grids without a complete match have a minimum conflict. |
| BoundLaw | 153 | 217 | Size is bounded by lines and quotes. It is zero exactly on an empty menu. |
| CompareLaw | 174 | 236 | Adding disagreements cannot increase a finite minimum. |
| OpenLaw | 199 | 258 | A quote is still open exactly when it matches every visible cell. |
| MatchLaw | 224 | 280 | A complete match is possible exactly when there is a visible match. |
| LossLaw | 236 | 290 | Given an original conflict, a sole disagreement characterizes loss of all public witnesses. |
| PeakLaw | 265 | 313 | The peak completion conflicts, and every conflicting completion includes its mismatches. |
| StepLaw | 307 | 352 | Raising one hidden flag drops the minimum by at most one. |
| FillLaw | 340 | 389 | The ordered walk realizes every smaller positive price. |
| IntervalLaw | 375 | 421 | For each fixed visible grid the positive minima form an exact interval. |
| StableLaw | 405 | 444 | A visible conflict attains the peak and uses fewer than all t positions. |
| FanLaw | 448 | 478 | The separate-line family realizes any allowed visible cost. |
| TravelLaw | 473 | 494 | The complete finite before-and-after spectrum, with arbitrary positive quote count. |
| EmptyLaw | 494 | 516 | The empty quote list has cost zero. |

Public h d uses false at the known unavailable index. It encodes a disabled source of disagreement. Same compares only the available cells. It leaves the private comparison free. Whole on Public is a match among visible lines only. MayMatch quantifies over completions. Cost records the existence of a view satisfying [Shortest.Minimum](common/Shortest.terms). The general formal proof never uses a search bound of 17. The Lean proof uses classical reasoning in places. The Rocq proof finds a minimum by splitting finite cases and using the previous branch rule.

## Reproduce a concrete statement

[Command](certify.py) · [Visible sample](visible.tsv) · [Report](examples/demo/range.json) · [Lean](examples/demo/Invoice.lean) · [Rocq](examples/demo/Invoice.v) · [Log](results/Save.txt)

Find **report_0** in either generated file. A public claim determines whether a matching quote survives in the visible grid. A second claim proves the minimum in the peak completion. The general interval theorem and uniqueness identify the exact endpoint for the submitted grid. For the visible example the report permits a match and each minimum from 1 through 4.

The synthetic prefix in the generated grid is a placeholder at position zero. Public suppresses it and Peak computes its own flags from the remaining data. The examples in range.json are illustrative completions, produced computationally. The general theorem proves that each listed size is possible. No proof asserts that any hypothetical price or hidden flag was supplied.

The visible-file mode accepts up to 16 complete item rows and 1–64 quotes in a UTF-8 TSV up to 256 KiB. The exact digest is checked against an independently supplied **visible** file. Input parsing, amount equality and the legal or organizational authority for disclosure are outside the proof. There is no private-line field. This does not automatically sanitize a sheet. Keep unapproved material out of the submitted copy. No user prices are bundled.

## Local replay

Open index.html directly. For the full replay use Python 3.11+, Lean 4.37.0-rc1 with leanexport, leanchecker and lean4lean, Rocq 9.3.1 with its standard library and rocqchk, and rustc 1.99.1. No third-party Rust crates are required.

~~~sh
python3 -B verify.py --only contract
python3 -B verify.py --dual --mutate
python3 -B check.py
python3 -B crosscheck.py
~~~

The second command checks assumptions and tries altered definitions in temporary copies. Both Lean readers receive one export. Rocq checks its separate proof terms. Shared bodies and finite agreement tests can expose translation mistakes. Reading the two primitive dictionaries and deciding whether they model your question remain human jobs.

Also run `python3 -B survey.py` and `python3 -B check_receipt.py` to repeat the small census and concrete handoff controls. The local command constructs fresh source and compares it against the stored bytes before replay. A failed or incomplete proof tool run supplies no checked statement.

## Evidence

- [Paired replay](results/Verification.txt). 25 shared bodies including 14 law statements. One Lean export with 14 public and 65 pinned results passed both readers. All 37 new Rocq proofs closed and rocqchk passed. Five altered claims failed per system.
- [Census](results/Survey.txt) · [Program](survey.py). For each of 5,054 visible sheets, enumerated all hidden flag words. These give 74,954 full sheets in the checked range, with zero through three visible items and one through four quotes.
- [Rust](rust/veil.rs) · [Tests](check.py) · [Log](results/Execution.txt). Checked two builds against the full small grid, 34 larger cases and 15 invalid inputs. The earlier Rust [search](rust/invoice.rs) and [branch reader](rust/branches.rs) also supply the concrete proof generator.
- [Generator](crosscheck.py) · [Output](results/Agreement.txt). Ten exact reports and twenty component proofs, including both zero visible lines and a 17-line case. Both proof systems rejected a higher endpoint, false certainty and a changed visible comparison.
- [Rehearsal](check_receipt.py) · [Results](results/Receipt.txt). Rejected changed visible data, source substitution, edits and missing information. Checked both a fixed conflict and an open case.
- [Browser report](results/Browser.txt). All 12,260 displayed scenarios of the small census were checked against explicit enumeration. Five widths, the public file path and the 16 by 64 limit were exercised offline.

## Unresolved

The upper example is one completion consistent with the supplied comparison model. Additional restrictions on hidden prices would require a narrower scope. The viewer makes no claim about other evidence.
