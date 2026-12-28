# One rule short · Proof and replay map

[Walkthrough](README.md) · [Viewer](index.html) · [Print example](example.pdf) · [Shared statements](common/EditPrice.terms) · [Vocabulary](common/Vocabulary.txt)

## Human notes

Hearthline on Dust for Christopher D. Pang’s forward workshop · 26 December 2026. In this study a line requires somebody in a given group to be tested **before** the broad quote. The original checklist has exactly the inclusion-minimal groups, once each. Removing an extra copy from a checklist containing repeats is a different problem. Positions are labeled even if their prices match. The star always designates the first quote column. Earlier and waiting positions form a partition. The formal row family can also be supplied directly.

## What is checked

[Lean](lean/EditPrice.lean) · [Rocq](rocq/EditPrice.v) · [Contract and verification](verify.py) · [Proof record](results/Verification.txt)

| Statement | Lean line | Rocq line | Meaning |
| --- | ---: | ---: | --- |
| MissLaw | 236 | 216 | The failure bit detects a waiting set meeting every row. |
| SmallLaw | 253 | 234 | Every hitting set contains an inclusion-minimal one. |
| FullLaw | 269 | 253 | The complete checklist passes exactly when a row has no waiting rival. |
| ReviewLaw | 278 | 260 | For a legal review order the checklist gives the broad quote’s sole survival verdict. |
| OnlyLaw | 305 | 286 | Only S fails exactly when S is waiting and each of its members is essential among those waiting. |
| DropLaw | 349 | 329 | The whole-line bit detects the false passes. |
| TrimLaw | 362 | 344 | The one-name bit detects the false refusals. |
| TurnLaw | 354 | 336 | Omission preserves passes. Shortening preserves refusals. |
| ShiftLaw | 373 | 364 | Moving the missing name earlier turns the first error into the opposite error. |
| IntervalLaw | 389 | 373 | Between the smallest witness and any larger witness every intermediate set works. |
| BaseLaw | 400 | 383 | The line, or its remaining names, is a witness for each valid edit. |
| PriceLaw | 429 | 417 | Tallying the bit over labeled orders equals the weighted set sum. |
| PointLaw | 467 | 449 | A nonnegative set sum equals one term iff every positive term occurs at that same set. |
| FloorLaw | 593 | 549 | The base set’s factorial weight is a lower bound. |
| NeighborsLaw | 601 | 555 | It is exact iff no single outside addition still changes the verdict. |
| PositiveLaw | 633 | 576 | Every applicable edit changes at least one order. |
| PartitionLaw | 637 | 582 | Disjoint rows covering all rivals attain the bound for whole lines. |
| BlueLaw | 662 | 604 | Blue BD, CE and DE separately admit 36, 60 and 24 orders. |
| GoldLaw | 666 | 607 | Gold CE admits 24. Dropping E alone blocks 72 on Blue and 84 on Gold. |
| CriticalLaw | 676 | 619 | The critical names coincide with a given minimal rule exactly on its false passes. |
| CoreLaw | 696 | 635 | When the critical names meet all rows they are already minimal, and conversely. |

An unused rival outside a base of size k can be added to make a larger witness if and only if the price exceeds k! × (m − k)!, where m counts all rivals. Each extra set contributes its own strictly positive weight. The search for equality therefore needs only the one-step neighbors. The shift law changes the number waiting, so it does not give a weight-preserving bijection.

For the Rust shortcut take the waiting rivals whose individual removal would let the original checklist pass. Each belongs to every currently failed minimal rule. If these critical names meet every row they form a minimal rule, so no different minimal rule can be failing too. A passing order with at least one row has no critical rule. For the rowless direct case the one rule is the empty set, which always fails. A present but empty row gives no rules and no applicable edit.

## Executable checks

[Rust reader](rust/edits.rs) · [Literal reference](check.py) · [Run record](results/Execution.txt) · [Browser tests](results/Browser.txt)

~~~sh
rustc --edition=2021 -Dwarnings -C overflow-checks=yes -O rust/edits.rs -o edits
printf '%s\n' 'all 5 19 12 22 24' 'price 5 20 5 19 12 22 24' 'order 5 20 0 5,1,2,3,4,6 19 12 22 24' | ./edits
~~~

- **all m rows…** counts all orders and original passes. The remaining fields show each group mask, the cost of losing it and then the prices for losing its individual names.
- **price m group removed rows…** takes 0 for the entire group or a rival number starting at 1. It returns the error direction, price, lower bound, smallest waiting set, a sample order and an extra rival witnessing strict inequality, or 0 if none exists.
- **order m group removed permutation rows…** inserts one comma-separated order with ★ first in the numbering. The two bits say whether the order passes before and after the edit.
- The reader accepts up to 17 rivals, 320 rows and 4,096 ASCII bytes per request. It computes a table on subsets and uses superset sums for the name edits. Requests outside the protocol return `invalid`. A proposed line that is not an indispensable group returns `not-minimal`.

The two builds matched 112,987 whole-line and 214,986 name edits across 74,963 ordered families with zero to four rows and rivals. Of the edits, 84,399 attained the bound. Seven examples were checked by literally replaying 33,869 edited orders per build. The largest controls compared 13 prices against formulas for 17 rivals. No traversal of 18! orders was used for those. Chrome checked 689 smaller families and the printed command for Blue was tested against the source sheet.

## Concrete receipts

[Generate or compare](certify.py) · [Paired replay](crosscheck.py) · [Lean reader](proof/Reader.lean) · [Rocq reader](proof/Reader.v) · [Proof examples](results/Agreement.txt) · [Sheet tests](results/Receipt.txt) · [CLI tests](results/CLI.txt)

The paired path handles up to five rivals and six matching rows. It tests every order against literal quote elimination and the edited list. On the formal side the reader checks minimality, group membership, exact total, floor, a one-step extension or a proof of isolation, then each inverse clock, waiting set and pair of outcomes. The driver checks exact request and file bytes, the deterministic choice of examples and which submitted schedule to print. Changing the schedule can preserve its waiting set. Changing the price sheet can preserve its masks. The sheet-bound comparison distinguishes both cases. Comparison needs your own copy of the input and a trusted kit.

The generic checks cover 21 new laws in each system. Twelve example edits give 25 individual orders, with 79 audited declarations including the readers. Eleven mutations were rejected per proof system. These checks do not certify either compiler or prove the Rust, Python or JavaScript programs correct for every input.

## Local replay

Open index.html directly. For the full replay use Python 3.11+, Lean 4.37.0-rc1 with leanexport, leanchecker and lean4lean, Rocq 9.3.1 with its standard library and rocqchk, and rustc 1.99.1. No third-party Rust crates are required.

~~~sh
python3 -B verify.py --only contract
python3 -B verify.py --dual --mutate
python3 -B check.py
python3 -B crosscheck.py
~~~

The second command checks assumptions and tries altered claims and definitions in temporary copies. Both Lean readers receive one export. Rocq checks its separate proof terms. Shared bodies and finite agreement tests can expose translation mistakes. Reading the two primitive dictionaries and deciding whether they model your question remain human jobs.

Also run `python3 -B check_receipt.py` and `python3 -B check_cli.py`. Follow the [Blue example](README.md#recheck-the-example) to regenerate a receipt.

## Unresolved

A reviewer deletes two rules together. When do their separate prices add exactly? Can three rules pass every pairwise check and still admit a new order together?
