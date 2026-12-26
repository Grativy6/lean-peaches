# The missing factors · Proof and replay map

[Walkthrough](README.md) · [Viewer](index.html) · [Common statements](common/MissingFactors.terms) · [Primitive vocabulary](common/Vocabulary.txt)

## Human notes

26 December 2026 · Hearthline for Christopher D. Pang. These theorems concern one ordered omission log or two neighboring logs for the same labeled sheet. A log counts schedules only under the specified procedure and testing limit.

## General results

[Lean](lean/MissingFactors.lean) · [Rocq](rocq/MissingFactors.v) · [Verifier](verify.py) · [Replay](results/Verification.txt)

| Statement | Lean line | Rocq line | Meaning |
| --- | ---: | ---: | --- |
| BoundLaw | 346 | 336 | With d omissions pending there are from d to d+n individually removable quotes. |
| CrossLaw | 372 | 358 | Whether a survivor is still waiting is exactly whether its width is smaller than the current removable factor. |
| PartitionLaw | 423 | 404 | Concatenate the two lists and subtract one. The result permutes the zero-based positions. |
| CompleteLaw | 442 | 416 | Each positive integer up to the total number of rows occurs. |
| ProductLaw | 457 | 431 | Multiplying the two lists gives the factorial. |
| AvailableLaw | 530 | 488 | The numerical formula equals the actual number of movable rows after any omission prefix. |
| BalanceLaw | 538 | 497 | Exact indexed count times the independent product of removable counts equals the factorial. |
| RenameLaw | 550 | 512 | Simultaneously permuting the sheet and presence mask preserves the removable count. |
| LocalLaw | 626 | 579 | Every prefix except the swapped midpoint has the same count through the end of the omission log. |
| SwapLaw | 662 | 614 | Across the changed prefix, schedule count times movable count is invariant. |
| EqualLaw | 684 | 632 | The two log counts coincide exactly when the intermediate movable counts coincide. |
| MoreLaw | 696 | 641 | The larger schedule count belongs to the smaller intermediate movable count. |
| RatioLaw | 712 | 650 | The larger count is at most n+1 times the smaller. |
| ThirtyLaw | 726 | 661 | The sample wait profiles both give the local product 30. |
| OutsideLaw | 729 | 664 | Beyond the omission domain a survivor renumbering can change the count on an arbitrary sheet. |
| WitnessLaw | 810 | 728 | A broad row, a blank and n specialists realize the two constant wait profiles. |
| SharpLaw | 863 | 763 | The ratio n+1 is attained after one neighboring swap for every positive n. |

The certificate requires coverage, verified first waits and a decreasing sort allowing ties. In each ordering the first b positions are the omitted rows in sequence. The next n survivor labels may be assigned differently. Adjacent requires the tables to agree row by row under a bounded permutation swapping the chosen omissions, including all item flags. The underlying price grid never changes.

There are 31 matching bodies and 17 common statements. A shared contract can still encode the wrong question. The Lean inventory contains 17 new results plus 99 pinned names and is replayed twice on one export. The Rocq side reports all 59 new proofs including helpers closed under the global context. Five mutations failed on each side. The definition of Free explicitly excludes absent quotes.

A failed extension led to OutsideLaw. We first tried allowing the local comparison past the last omission. After two omissions, a third step could remove a survivor in whichever internal order was used. In an unrestricted table of five rows that changes two removable rows to one. The corrected local statement stops at b. The real exchange theorem compares positions inside this bound.

## One case

[Original TSV](visible.tsv) · [Receipt](examples/demo/review.json) · [Lean](examples/demo/Invoice.lean) · [Rocq](examples/demo/Invoice.v) · [Issue log](results/Save.txt)

- Each report checks both factor lists, the sorting, relabeling and exact schedule count. Each rows theorem checks every removable row indicator in the original column coordinates. The pair theorem binds the neighboring positions and their local equality. The formal column indices are zero-based. JSON and command line IDs are one-based.
- The [Lean reader](proof/Reader.lean) and [Rocq reader](proof/Reader.v) support the [case compiler](crosscheck.py). [Lean examples](examples/Invoice.lean) · [Rocq examples](examples/Invoice.v) · [Verification](results/Agreement.txt). Nineteen inventories, sixteen membership checks, seven local equalities and five general reader results were audited in each system. Seven substitutions failed, including a correct product with the factors at the wrong times, and a correct number of choices with the wrong identities.
- [Utility](certify.py) · [Handoff tests](check_receipt.py) · [Log](results/Receipt.txt). A new receipt directory must be unused. A comparison regenerates the sources locally from the separate request. It treats the other party’s proof files as data. The sheet mode checks the visible bytes. The direct flags shown by the page omit the price bytes. Twenty-seven refusal tests passed.

Use a UTF-8 TSV up to 256 KiB. Start with Line and Invoice, then one through six named quote columns. Use at most five visible items, nonnegative amounts with at most nine whole digits and two decimals and distinct labels. Align the units yourself. A direct comparison can also use the empty menu. A dash marks no omissions, or an empty word on a zero-item sheet. Omit the swap option for a single-log comparison.

## Executable checks

[Factor reader](rust/choices.rs) · [Slot reader](rust/route.rs) · [Full order reader](rust/orders.rs) · [Independent Python](check.py) · [Execution](results/Execution.txt)

~~~sh
bin="$(mktemp -d)/choices"
rustc -Dwarnings --edition=2021 -O rust/choices.rs -o "$bin"
printf '%s\n' 'swap 4 1 4,5 1 0111 1011 1100 0011 0110' | "$bin"
~~~

The output starts with 15 histories, removable factors 4,2, slots 1,3,5 and two masks for the removable columns. A mask’s low bit names the first quote. After the separator come 2 and 3, the new mask and the predicted 10. The new reader obtains the changed count from just one new active set. The independent checks also rerun both complete logs. Standalone bounds are 34 quotes, 17 items and cap 17. Unsigned 128-bit arithmetic holds 34!.

Two builds per reader tested 4,490 table and cap settings, with 0–3 items, at most 5, 5, 4 and 3 quotes respectively, caps zero through one above the item count, and 55,462 literal permutations. Among 149,362 proposed logs, 30,670 were possible. The 29,001 adjacent pairs were tested in both directions, with 4,590 unequal counts and 2,790 attaining the ratio bound. The five-quote example was additional. Also tested 37 sharp and large cases and 18 bad inputs per build. These frequencies describe the grid only.

[Browser checks](results/Browser.txt) cover all 3,398 branches of a smaller grid and buyer exercise together, 1,272 literal orders, 700 directed swaps, all 17 slider positions and five screen widths. The viewer calculates on the spot. It does not run the proof tools.

## Local replay

Open index.html directly. For the full replay use Python 3.11+, Lean 4.37.0-rc1 with leanexport, leanchecker and lean4lean, Rocq 9.3.1 with its standard library and rocqchk, and rustc 1.99.1. No third-party Rust crates are required.

~~~sh
python3 -B verify.py --only contract
python3 -B verify.py --dual --mutate
python3 -B check.py
python3 -B crosscheck.py
~~~

The second command checks assumptions and tries altered definitions in temporary copies. Both Lean readers receive one export. Rocq checks its separate proof terms. Shared bodies and finite agreement tests can expose translation mistakes. Reading the two primitive dictionaries and deciding whether they model your question remain human jobs.

Run `python3 -B check_receipt.py` to replay the handoff tests. A zero count is a checked impossibility for the specified ending and log. A failed replay is a separate condition.

## Unresolved

How much work remains if the order of the omissions is itself unavailable?
