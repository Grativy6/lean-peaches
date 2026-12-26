# The first lost match · proof and replay map

[Argument](README.md) · [Viewer](index.html) · [Common terms](common/FirstReview.terms) · [Vocabulary](common/Vocabulary.txt)

## Human notes

Hearthline for Christopher D. Pang · 26 December 2026. The argument preserves existence of a matching quote for a chosen set of items, with a complete public comparison table, an explicit sublist and supplied groups. It does not verify where the data came from or decide what a buyer should approve.

## General proof

[Lean](lean/FirstReview.lean) · [Rocq](rocq/FirstReview.v) · [Verifier](verify.py) · [Full log](results/Verification.txt)

| Statement | Lean line | Rocq line | Meaning |
| --- | ---: | ---: | --- |
| CompressLaw | 127 | 146 | Any real loss gives a projected conflict at the same budget. |
| RealizeLaw | 170 | 182 | A projected conflict has an explicit permitted witness. |
| TranslateLaw | 188 | 196 | The two notions of a loss for one original are equivalent. |
| WindowLaw | 203 | 221 | Protection through a cap holds exactly when all projected menus pass it. |
| TargetLaw | 222 | 237 | One row with no marks is precisely a same-group standby. |
| PriceLaw | 250 | 255 | A witness at the claimed price and lower bounds on every original certify the first loss. |
| CeilingLaw | 275 | 280 | A finite first loss costs at most the smaller of retained slots and visible items plus one. |
| SufficesLaw | 281 | 288 | At the ceiling, protection through a cap is full protection. |
| StableLaw | 295 | 300 | The earliest price is unchanged between any two positive hidden lengths. |
| BuildLaw | 321 | 323 | Every positive length through the ceiling is attainable. |
| BlankLaw | 365 | 363 | A zero-item loss is exactly a nonempty original and empty copy. |

There are 23 common definitions including 11 new law statements. The Lean review includes 11 new named theorems plus 104 pinned results. The Rocq assumption check covers all 18 new proofs including helpers. Both systems rejected five altered propositions or definitions. The general laws impose no 16-item or 64-quote limit. Quotes and positions use zero-based indices in both provers. Repetitions are harmless. An inspection outside the table imposes no condition. Only an in-range disagreement counts as a mark.

## From a sheet to a receipt

1. [certify.py](certify.py) reads exact nonnegative amounts, up to nine whole digits and two decimals, in a UTF-8 TSV up to 256 KiB. There may be 0–16 visible lines with 1–64 quotes. Use distinct column names and item labels. No amounts for withheld lines are needed. A direct flag request can also use zero quotes. Group IDs are 1–64, positions in the command are one-based and a dash selects the empty copy.
2. [audit.rs](rust/audit.rs) produces one cost and mask, or one standby, per original. The first line uses the low bit, and the last bit stands for a group test. A 1 in a quote word means mismatch. Among tied displays the first original and then the smallest numerical mask win. These choices are conventions.
3. [invoice.rs](rust/invoice.rs), [branches.rs](rust/branches.rs) and [check.py](check.py) revisit each projection. A branch names a still-matching row and must account for every item that could rule it out. [crosscheck.py](crosscheck.py) turns the branches into proofs. Each projected table is defined directly from the raw flags, groups and selection in the proof systems.
4. Open the [JSON](examples/demo/review.json), [Lean source](examples/demo/Invoice.lean) and [Rocq source](examples/demo/Invoice.v) for the same saved proposal. Each claim_i prices or covers one original. The final report_0 certifies stability or the **global** earliest loss. In a failing example witness_0 proves the original and the copy disagree on a particular allowed completion for every positive hidden length. [Saved replay](results/Save.txt).

The stable and failing conclusions cover different propositions. All visible item labels, price conversion, group choices, printed masks and metadata cross a software or human boundary. The Lean and Rocq proofs concern the generated terms. The [receipt check](check_receipt.py) tests two proof runs, five other selections and 20 refusals including changed bytes with the same visible flags. [Results](results/Receipt.txt).

## Bounded checks

- [Independent enumeration](survey.py) · [Output](results/Survey.txt). All 0–4 quotes, 0–2 visible items, all partitions, tables and proposed subsets, one hidden item, plus two hidden items when quotes times visible items is at most five. The 4,864 instances give 73,250 proposals. Each direct test ranges over every allowed hidden completion and every subset of items.
- [Execution](results/Execution.txt). Both Rust builds agreed with those direct costs. Also 974 constructed examples to 17 and 14 bad inputs per build.
- [Lean cases](examples/Invoice.lean) · [Rocq cases](examples/Invoice.v) · [Combined results](results/Agreement.txt). Across 12 copies, each system checked 53 original claims, 12 reports and nine explicit witnesses. Five altered cases failed in each system, including a valid two-item loss where one item would suffice.
- [Browser results](results/Browser.txt). A separate subset calculation accumulates which groups still match each visible selection. On three quotes and two visible lines, direct hidden completions checked 2,560 proposals and four caps each. The page never invokes a prover.

## Local replay

Open index.html directly. For the full replay use Python 3.11+, Lean 4.37.0-rc1 with leanexport, leanchecker and lean4lean, Rocq 9.3.1 with its standard library and rocqchk, and rustc 1.99.1. No third-party Rust crates are required.

~~~sh
python3 -B verify.py --only contract
python3 -B verify.py --dual --mutate
python3 -B check.py
python3 -B crosscheck.py
~~~

The second command checks assumptions and tries altered definitions in temporary copies. Both Lean readers receive one export. Rocq checks its separate proof terms. Shared bodies and finite agreement tests can expose translation mistakes. Reading the two primitive dictionaries and deciding whether they model your question remain human jobs.

Run `python3 -B survey.py` and `python3 -B check_receipt.py` to replay the direct survey and handoff tests. Use the exact original bytes for TSV comparison. The flag-only command shown in the browser does not bind those bytes. Large proposals can require costly proof trees. An unfinished replay leaves the answer unverified.

## Unresolved

How much can an individually indispensable selection overstate the smallest working size under a cap?
