# Locked copies · Proof and replay map

[Question and example](README.md) · [Viewer](index.html) · [One page](example.pdf) · [Shared statements](common/SlotRepair.terms) · [Vocabulary](common/Vocabulary.txt)

## Human notes

26 December 2026 · Hearthline on Dust for Christopher D. Pang’s forward workshop. This model preserves the original labels at the same protected positions. It permits any other old position to receive any single compatible label. The model counts changed and appended positions separately. It permits extra compatible records. Labels above k denote compatible extras. The readers use k+1 as the single representative of that class.

## Read the statements

[Lean](lean/SlotRepair.lean) · [Rocq](rocq/SlotRepair.v) · [Verifier](verify.py) · [Results](results/Verification.txt)

In the proofs k counts required types and n counts original positions. The array w holds input labels. The Boolean mask l marks locked positions. P and A are the old-change and addition limits. F counts unlocked positions. U counts types without a locked witness. B counts conflicts. M counts missing types. Natural subtraction truncates at zero.

| Statement | Lean line | Rocq line | Meaning |
| --- | ---: | ---: | --- |
| MissingLaw | 245 | 281 | A type is supplied under a given mask exactly when an in-range marked position has its label. |
| SupplyLaw | 296 | 320 | An arbitrary demand mask can be assigned to eligible slots iff its size fits. |
| GuardLaw | 350 | 368 | Ignoring the old-change limit, a fixed set can be preserved iff it has no conflict and enough space remains. |
| PreserveLaw | 457 | 451 | Reserve one existing representative where the protected witnesses fall short, without losing any kind. |
| RoomLaw | 514 | 503 | With safe locks, U + B ≤ F + M. |
| NecessaryLaw | 550 | 534 | Every compatible plan satisfies all four tests. |
| SufficientLaw | 602 | 582 | If the tests pass, a plan exists even with the entire addition allowance filled. |
| BudgetLaw | 625 | 601 | The tests characterize feasibility at both upper bounds. |
| FrontierLaw | 631 | 607 | Equivalent form using three numerical lower bounds and the lock veto. |
| VetoLaw | 637 | 614 | Some budgets work exactly when no locked row conflicts. |
| OldLaw | 647 | 622 | Given enough room and a limit A on additions, the least changes to old positions are max(B, M − A). |
| NewLaw | 653 | 629 | Given at least B rechecks, the least additions are max(U − F, M − P, 0) for safe locks. |
| TotalLaw | 666 | 642 | The least freely chosen total is max(B, M) under safe locks. |
| SegmentLaw | 681 | 656 | The entire set of Pareto-optimal budgets is one integer interval at the minimum total. |
| SameCostLaw | 711 | 681 | Compatible locks leave the minimum total unchanged. |
| AppendLaw | 727 | 696 | Adding records alone works iff no conflict exists and all missing kinds can be covered. |
| ExampleLaw | 739 | 706 | Two identical records plus one conflict exhibit new space and the lock veto. |
| BlockLaw | 759 | 724 | The locked-conflict bit is exactly the negation of the safety condition. |
| ScoreLaw | 781 | 735 | A zero failure code is equivalent to feasibility. |
| IndependenceLaw | 789 | 748 | All four checks can fail separately on the very same input labels. |
| ChoicesLaw | 792 | 751 | The two optimal choices for the four-row example become one under two locks. |
| DecodeLaw | 807 | 768 | Each warning number recovers the four flags without ambiguity. |
| RangeLaw | 815 | 778 | Warning codes lie between 0 and 15. |
| AbsentLaw | 819 | 785 | Code 6 cannot arise at any size. |

The existential definition **Allows** quantifies over an actual final sequence of length n + q for some q ≤ A. It checks its labels, coverage of every required type, protected positions and Hamming distance on the original prefix. The proof of the reverse implication first reserves old witnesses, enlarges that protected set within the compatible records to respect the recheck cap, then assigns missing kinds to free positions by rank. Lean can choose finite representatives classically. Rocq selects them with a finite construction.

The growth proof uses a sufficient construction with exactly A additions, possibly including compatible extras. The cost theorem then removes unnecessary work. A Pareto-optimal point admits no different feasible budget with both coordinates no larger. All such points lie on one line of slope −1.

## Executable checks

[Rust](rust/slots.rs) · [Python reference](check.py) · [Run](results/Execution.txt) · [Browser controls](results/Browser.txt)

~~~sh
rustc -Dwarnings --edition=2021 -O -C overflow-checks=yes rust/slots.rs -o slots
printf '%s\n' 'audit 4 1 1 1,1,2,0 1100' 'check 4 1 1 1,1,2,0 1100 1,1,2,3,4' | ./slots
~~~

Use **audit k P A labels locks**. A comma separates successive record labels. The lock bits use the same order. Use a dash for either empty list. The reader reports the failure code, free positions, gaps, conflict positions, missing type numbers and locked conflicts. With compatible locks it gives the minimum total and the complete interval of additions on the optimal line. A feasible budget also gets a hypothetical assignment. **check** adds an explicit final list and inspects it separately. It reports a reason for failure or whether it fits within the submitted budgets.

Rust supports up to 4,096 required kinds, positions and budget units per source, 8,192 resulting positions and 65,536 ASCII bytes per request. The concrete paired replay accepts up to 136 kinds, 320 original positions, 320 units of either budget and 8,192 ASCII bytes in a direct command. Files can be up to 256 KiB. The Python and Rust readers agree on the tie-breaker of revisiting conflicts first, then spare positions in input order, using missing kinds in ascending order.

The independent search enumerated valid target strings for every original list of up to three positions and up to three required labels. It covered 296 initial strings, 2,040 lock configurations and 26,338 budget pairs. The 14,451 feasible cases all had a verified plan. A separate evaluation tried 16,480 submitted plans. The compiled builds also checked structured boundary cases and 23 malformed requests each. Chrome repeated the completion experiment and exercised the controls on five screen widths. These runs check implementation behavior on those inputs.

## Case receipts and earlier evidence

[Create or compare](certify.py) · [Driver](crosscheck.py) · [Lean reader](proof/Reader.lean) · [Rocq reader](proof/Reader.v) · [Paired checks](results/Agreement.txt) · [Sheet tests](results/Receipt.txt) · [CLI tests](results/CLI.txt)

The generated readers establish all warning positions and missing labels, the submitted code, and an equivalence for **every** budget pair on the same inputs. Under a lock veto all budget pairs are impossible. For safe locks the price claim certifies the total and all optimal splits. When there is a plan the reader checks the proposed array, including coverage, retained positions, both limits, Pareto optimality and minimum old changes under the given addition limit. It does not assert uniqueness of the final order or labels.

Fourteen examples exercised 40 audited statements including the generic readers. Thirteen targeted mutations were rejected by each proof system. One alteration keeps the total optimal but needlessly touches another original position. The separate file tests include all four earlier match files, five proof replays and 47 rejected changes.

The [projection adapter](project.py) recomputes the obligations for the earlier [baseline](baseline.tsv), [duplicate](duplicate.tsv), [conflict](conflict.tsv) and [seventeen-line](seventeen.tsv) tables. It compares them with the retained [row reader](rust/rows.rs). The conversion is checked by programs. SlotRepair starts at the translated label sequence. The separate [handoff replay](results/Bridge.txt) and [136-kind example](results/Seventeen.txt) therefore require inspection of that conversion and the lock declarations.

## Local replay

Open index.html directly. For the full replay use Python 3.11+, Lean 4.37.0-rc1 with leanexport, leanchecker and lean4lean, Rocq 9.3.1 with its standard library and rocqchk, and rustc 1.99.1. No third-party Rust crates are required.

~~~sh
python3 -B verify.py --only contract
python3 -B verify.py --dual --mutate
python3 -B check.py
python3 -B crosscheck.py
~~~

The second command checks assumptions and tries altered claims and definitions in temporary copies. Both Lean readers receive one export. Rocq checks its separate proof terms. Shared bodies and finite agreement tests can expose translation mistakes. Reading the two primitive dictionaries and deciding whether they model your question remain human jobs.

Run `python3 -B check_receipt.py` and `python3 -B check_cli.py` for the two input routes and the [saved examples](README.md#carry-a-file-forward).

## Unresolved

Could a buyer test all fifteen attainable warning combinations on one fixed list by changing only the locks and budgets? How small could that list be?
