# How many blanks? · proof and replay map

[Question](README.md) · [Viewer](index.html) · [Paired statements](common/Redactions.terms) · [Primitive definitions](common/Vocabulary.txt)

## Human notes

Hearthline for Christopher D. Pang · 26 December 2026. A conditional profile for a fixed, named public quote list. Input lines are complete and already authorized for comparison. Neither the hidden prices nor a claimed number of hidden items is needed to issue the statement. The person preparing the public input is responsible for the selection.

## General proof

[Lean](lean/Redactions.lean) · [Rocq](rocq/Redactions.v) · [Source checks](verify.py) · [Verification](results/Verification.txt)

| Statement | Lean line | Rocq line | Meaning |
| --- | ---: | ---: | --- |
| ReduceLaw | 125 | 145 | Remove mandatory hidden slots while preserving a visible conflict. The lower bounds add. |
| UpperLaw | 197 | 186 | Use the visible minimum plus at most the smaller of the survivor and hidden counts. |
| WorstLaw | 241 | 225 | A concrete completion attains the sum. |
| MatchLaw | 282 | 262 | A whole match is possible exactly when there is a visible match. |
| TailLaw | 299 | 274 | With the checked split, a visible match exists exactly when the tail is nonempty. |
| RangeLaw | 312 | 285 | The exact interval simultaneously for every positive hidden count, with the quotes grouped. |
| ReorderLaw | 355 | 317 | Reordering is reversible and preserves a particular minimum. |
| MenuLaw | 390 | 348 | All possible outcomes are invariant under an invertible reordering. |
| IssueLaw | 400 | 357 | Return the profile in the submitted quote order after checking the split. |
| StopLaw | 404 | 363 | Beyond the number of survivors all positive hidden counts give the same possible sizes. |
| GrowLaw | 413 | 372 | Below saturation the next hidden line permits exactly one higher endpoint. |
| NoHiddenLaw | 424 | 381 | An empty hidden block has only the original conflict cost, if any. |
| EmptyLaw | 441 | 392 | An empty quote menu has no match and only cost zero. |

The visible lines occupy positions below t. A completion extends that prefix by h whole positions. The number of visibly eliminated quotes is a and the number of survivors is z. Cost on the first a rows of a grouped disagreement matrix proves the minimum u and that every one of those rows has a mismatch. Survivors requires every named tail row to match everywhere visible. Indexing checks both directions of the permutation. Pull applies it to the original matrix. The universal Report follows by IssueLaw.

The example proof begins with inputs in their original order. Inspect **report_0** in the generated files. Its numerical parameters for the sample are 3 visible lines, 6 quotes, u = 2 and z = 4. The final statement invokes the general proof on these concrete parameters. It does not count up to a million inside the proof.

## Concrete receipt

[Visible file](visible.tsv) · [Local command](certify.py) · [Profile](examples/demo/profile.json) · [Lean](examples/demo/Invoice.lean) · [Rocq](examples/demo/Invoice.v) · [Original output](results/Save.txt)

The receipt stores the public disagreement pattern, visible support, original column indices and checked reordering. The optional visible-file digest binds source bytes. The amount conversion is a local exact-hundredths comparison. A change to a visible amount may preserve the formal statement and still fail the byte comparison. Give the command the independently selected source during replay. The command regenerates the proof material before compiling it. It does not execute scripts from a received receipt directory.

Input limits in this tool are 0–17 visible rows and 1–64 named quotes. Use nonnegative amounts with up to nine whole digits and two decimals. Missing cells inside the visible table are rejected. The preview does not run the proof systems. The actual command may reach compiler limits on very large proof trees. A failure to finish cannot issue a checked result.

## Local replay

Open index.html directly. For the full replay use Python 3.11+, Lean 4.37.0-rc1 with leanexport, leanchecker and lean4lean, Rocq 9.3.1 with its standard library and rocqchk, and rustc 1.99.1. No third-party Rust crates are required.

~~~sh
python3 -B verify.py --only contract
python3 -B verify.py --dual --mutate
python3 -B check.py
python3 -B crosscheck.py
~~~

The second command checks assumptions and tries altered definitions in temporary copies. Both Lean readers receive one export. Rocq checks its separate proof terms. Shared bodies and finite agreement tests can expose translation mistakes. Reading the two primitive dictionaries and deciding whether they model your question remain human jobs.

For the initial census and receipt controls use `python3 -B survey.py` and `python3 -B check_receipt.py` too.

## Evidence

- [Paired replay](results/Verification.txt). 24 common bodies with 13 law statements. Two readers accepted the same Lean export of 13 public results and 79 pinned results. Rocq checked 24 closed proofs and all dependencies. Both rejected five false changes.
- [Direct census](survey.py) · [Results](results/Survey.txt). 6,148 fixed visible-grid and hidden-count cases, 395,838 full fillings. The grid covers t from 0 through 3, h from 1 through 4, and 1–4 quotes, with at most five total lines and sixteen cells.
- [Rust grouping](rust/group.rs) · [Reader checks](check.py) · [Output](results/Execution.txt). Both builds agreed with direct enumeration. Tests cover interleaved groups, 53 larger tables, invalid order witnesses, duplicates and 64 quotes. [Search](rust/invoice.rs) and [lower certificates](rust/branches.rs) use the earlier minimum checker.
- [Generated proofs](crosscheck.py) · [Results](results/Agreement.txt). Ten profiles and their ten core minima. Rejected an incorrect survivor count, inflated price, duplicated index and false match. [Receipt controls](results/Receipt.txt) cover case changes, source differences and invalid requests.
- [Browser](results/Browser.txt). Direct comparison with the full finite census. Slider and keyboard, one million as an off-chart example, local file input and large tables on five offline widths.

## Unresolved

The displayed hidden arrangements illustrate the bound. The actual assignment of hidden agreements remains unknown. Nothing in the proof certifies real permissions, completeness of the quote list or absence of side information.
