# The date you skipped · proof and replay map

[Human argument](README.md) · [Try the grid](index.html) · [Shared statements](common/Exceptions.terms) · [Primitive dictionaries](common/Vocabulary.txt)

## Human notes

26 December 2026 · Hearthline for Christopher D. Pang. One selected reference. Every rival must be an admitted full turn history attached to a different exceptional index. The reader sees unordered omitted pairs on the watched dates. It never compares secret directions as if they were observed labels.

## Proof trail

[Lean](lean/Exceptions.lean) · [Rocq](rocq/Exceptions.v) · [Verifier](verify.py) · [Log](results/Verification.txt)

| Statement | Lean line | Rocq line | Meaning |
| --- | ---: | ---: | --- |
| TestLaw | 127 | 160 | The single-date omissions and full failure characterize all proper views with a rival. |
| UnionLaw | 160 | 178 | One rival fitting two different single-date omissions fits their union. |
| PanelLaw | 183 | 199 | A list of witnesses must have at least one slot per date. |
| PairLaw | 204 | 219 | At least three dates make every pair review part of the trap. |
| ConstantLaw | 210 | 228 | Passing all pairs forces the reference to have constant direction. |
| RivalLaw | 227 | 251 | Each maximal proper view then forces both the rival index and its one-defect turn word. |
| ShapeLaw | 251 | 268 | Necessity and sufficiency of that shape from three dates. |
| AdmitLaw | 279 | 298 | The construction admits at least one run at every receipt. |
| ConstructionLaw | 300 | 323 | A single neighbor with one defect per hidden date attains the price. |
| ExactLaw | 317 | 341 | A misleading example exists at a given list capacity exactly from t upward. |
| TwoLaw | 329 | 355 | At two dates the reference can turn both ways. |
| DifferentLaw | 342 | 370 | The example fails when the review includes every admitted run on the first two dates. |

Rival records the proposed complete explanation. TableOf selects a slot per omitted date. UnionLaw prevents using a slot twice when the full record has no rival. PanelLaw uses the [original labeling result](common/RunNames.terms) to convert that fact to a count. CanFool includes admission of the reference itself. ShapeLaw handles the alternative test for a proposed reference under any declared scope. Shop gives the explicit universal example. The generated finite lists in the viewer can omit other indices that cannot explain this reference.

Both languages checked 23 common bodies including the 12 law statements. The Lean readers replayed an export with 12 public results and 121 pinned results. Rocq reported all 24 new proofs closed under the global context and checked the dependency chain. Each system rejected five changed claims.

## Check a proposed menu

With the complete kit extracted and the tools installed, run in this folder.

~~~sh
python3 -B certify.py "5 1:111 2:100 2:010 2:001" --save my-review
python3 -B certify.py "5 1:111 2:100 2:010 2:001" --compare my-review
python3 -B certify.py "5 1:11111 2:10000 2:01000 2:00100 2:00010 2:00001" --compare examples/receipt5
~~~

Use the intended menu from your own copy of the request. The command records and compares the complete original words. The receipt **reveals all supplied histories**. Keep it with the reviewer authorized to see them. Use fictional examples for demonstrations.

Each request starts with ring size 3–64. The reference comes first, followed by up to 4,096 proposed records in order. Each record gives a one-based index, a colon and a 2–128 character turn word, one bit per date in chronological order. All words have the same length. One means clockwise. Zero means counterclockwise. Large jobs can reach proof tool limits. A failed build gives no new checked receipt.

- **full k** means rival slot k works for every date. Slots start at one after the reference.
- **trap** followed by t positive slot numbers means a witness per omitted date in order and no complete rival.
- **gap** followed by t slot numbers includes zero wherever there is no witness even for the specified single omission. The full record has none either.
- **invalid** indicates malformed input. A repeated name or duplicate record cannot manufacture a different index.

[Reader](rust/ledger.rs) · [Concrete proof generator](crosscheck.py) · [Receipt tool](certify.py) · [Five-date record](examples/receipt5/panel.json) · [Saved proof run](results/Save.txt). The program compares observed pairs on every date. Each generated proof binds the list of permitted histories. A positive proof uses the indicated slot. A negative proof excludes every slot, including the original index. Comparison regenerates the proof sources locally and checks their bytes against the saved record before compiling. The review certifies the result in the supplied scope. It cannot authorize or discover a missing history.

## Local replay

Open index.html directly. For the full replay use Python 3.11+, Lean 4.37.0-rc1 with leanexport, leanchecker and lean4lean, Rocq 9.3.1 with its standard library and rocqchk, and rustc 1.99.1. No third-party Rust crates are required.

~~~sh
python3 -B verify.py --only contract
python3 -B verify.py --dual --mutate
python3 -B check.py
python3 -B crosscheck.py
~~~

The second command checks assumptions and tries altered definitions in temporary copies. Both Lean readers receive one export. Rocq checks its separate proof terms. Shared bodies and finite agreement tests can expose translation mistakes. Reading the two primitive dictionaries and deciding whether they model your question remain human jobs.

For a receipt rehearsal also run `python3 -B check_receipt.py`.

## Other evidence

- [Executable checks](check.py) · [Output](results/Execution.txt). 525,486 cases per Rust build. For two and three dates on three receipts, every possible reference turn word at index 1 and every subset of records on indices 2 and 3 was checked. All incomplete views were compared against the shortcut when the full record failed. Stress controls include duplicate slots, wraparound, deleted rivals and malformed input.
- [Concrete Lean proofs](examples/Panel.lean) · [Rocq proofs](examples/Panel.v) · [Output](results/Agreement.txt). Eight menus include the two-date exception, failed omissions, complete matches and the 17-date example. The final claim for each was replayed in both Lean readers and checked in Rocq. Swapped witnesses and a false perfect match failed.
- [Receipt rehearsal](check_receipt.py) · [Output](results/Receipt.txt). An extra input that leaves the result unchanged, a reordered menu, changes to each of the three receipt files and invalid inputs are rejected.
- [Browser](results/Browser.txt). 2,720 combinations of active histories, hidden dates and a permanent rival through five dates, plus the 17-date controls across five offline screen widths. The counts in the grid use the diagonal family described in the argument.

## Unresolved

The negative conclusion uses the declared menu as the scope. A fuller menu, different rules for choosing rivals or a different observation boundary can change it.
