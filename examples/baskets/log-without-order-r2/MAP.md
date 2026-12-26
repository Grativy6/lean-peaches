# The order is gone · Proof and replay map

[Walkthrough](README.md) · [Viewer](index.html) · [Shared statements](common/ForgottenOrder.terms) · [Vocabulary](common/Vocabulary.txt)

## Human notes

Hearthline for Christopher D. Pang · 26 December 2026. Conditions include a complete visible table, identical item alignment, distinct quote positions, a cap on the number checked together and one attempted removal per quote. No probabilistic model is assumed. Orders are labeled by the original quote indices.

### Direct command correction · Revision 2

The initial direct flag entry point looked for a retired option name. This edition accepts the same working example in sheet and flag form and tests the real command with [check_cli.py](check_cli.py). The proof inputs match byte for byte. Only TSV mode binds the price sheet. [CLI result](results/CLI.txt). Run `python3 -B check_cli.py` from this kit to repeat it. The formal sources, Rust readers, viewer and mathematical statements are unchanged.

## General results

[Lean](lean/ForgottenOrder.lean) · [Rocq](rocq/ForgottenOrder.v) · [Verifier](verify.py) · [Recorded verification](results/Verification.txt)

| Statement | Lean line | Rocq line | Meaning |
| --- | ---: | ---: | --- |
| RangeLaw | 264 | 294 | A legal path’s label lies below the counted number of leaves. |
| DisjointLaw | 275 | 306 | Equal labels of legal paths imply agreement at every index of the path. |
| LabelLaw | 300 | 323 | Every in-range label has a legal path. |
| ClockLaw | 407 | 385 | A full legal path attempts each original row once and admits a clock. |
| WalkLaw | 472 | 447 | Under coverage, legal paths are exactly the schedules accepted by the earlier simulator. |
| ForcedLaw | 584 | 569 | A forced pending survivor can be processed first at the cost of one factor equal to the number pending. |
| SplitLaw | 674 | 631 | The pending population splits into removable and forced counts when the whole target is pending. |
| RecurrenceLaw | 694 | 646 | Clearing forced starts gives an exact integer recurrence using only possible omissions. |
| StopLaw | 759 | 699 | When no row is removable all pending decisions can occur in any order. |
| JumpLaw | 775 | 712 | Skipping the forced decisions in the recurrence leaves the original tree count unchanged. |
| TotalLaw | 814 | 740 | The shortcut and the full decision tree agree on a covered target. |
| IndexLaw | 818 | 746 | The conditional count indexes the histories without collisions or missing labels. |
| PositiveLaw | 833 | 757 | A covered target has a positive count exactly when it has a sole-match test for each survivor. |
| UncoveredLaw | 845 | 767 | An uncovered target admits no history. |
| GuardLaw | 849 | 773 | Skipping the coverage check can return one for an impossible empty ending. |
| SameLabelLaw | 855 | 780 | Agreement on all scheduled positions gives the same index, ignoring the unused tail. |
| CheckLaw | 879 | 789 | An executable coverage check is equivalent to the mathematical coverage condition. |
| AnswerLaw | 894 | 803 | The guarded answer indexes exactly the valid histories, including zero-count inputs. |
| ExistsLaw | 907 | 814 | The guarded answer is positive exactly for irreducible covers. |

A mark records whether a quote is in the target or still waiting for its decision. Live is their union. This distinction lets the full reference tree move one protected keep at a time while preserving what later reviewers see. Jump recurses only on omitted rows with all survivors still pending. The executable memoizes equivalent subsets. The math proves the recurrence, its division and its equality to the exhaustive path count. It does not verify the machine code of the memo table.

Within both languages a legal path branches on the next original row, deleting it from the set of pending decisions. Each label starts after the full subtrees of smaller next choices. The two formalizations use their own recursive folds for paths, ranks and counts. Review the primitive headers separately from the 40 common definitions and statements. Lean checked 19 public theorems and 116 pinned results with two readers on one export. Rocq reported 51 new closed proofs including helpers. Each rejected five alterations.

## A particular review

[Original visible bytes](visible.tsv) · [JSON](examples/demo/review.json) · [Lean](examples/demo/Invoice.lean) · [Rocq](examples/demo/Invoice.v) · [Replay](results/Save.txt)

The sample checks 25 histories. The first-branch counts on A, B, C, D, E are 0, 0, 5, 12, 8. The formal order vector 3,2,4,0,1 is the zero-based sequence of quote IDs. Its label is 9. The user-facing quote IDs are one-based while the label starts at zero.

- [Lean reader](proof/Reader.lean) · [Rocq reader](proof/Reader.v) · [Generator](crosscheck.py). The generated statements bind the binary comparison matrix, proposed ending, coverage result, guarded answer and individual order when present. On covered nonempty sheets the reader also checks the first-branch vector against the full tree.
- [Lean cases](examples/Invoice.lean) · [Rocq cases](examples/Invoice.v) · [Results](results/Agreement.txt). Eleven counts, eight concrete schedules, eight first-branch vectors and three reader results in each system. Six false proposals failed per prover, including the correct total with two first-branch counts exchanged.
- [Receipt utility](certify.py) · [Handoff controls](check_receipt.py) · [Log](results/Receipt.txt). Two different positive endings and a zero result, plus 27 refusals. Comparison rebuilds fresh proof sources from separately supplied inputs. It treats received files as data. The original bytes matter when using TSV input. The flag command shown in the viewer omits them.

The case compiler uses at most five visible items, five quotes and cap 17. Use Line and Invoice first, then one named column per quote. TSV inputs use UTF-8, up to 256 KiB, with distinct labels, nonnegative amounts up to nine whole digits and two decimals. Direct flag input also permits zero quotes. The standalone reader accepts up to 17 items, cap 17, 34 quotes and 20 omissions.

## Runtime tests

[Subset reader](rust/summary.rs) · [Earlier log reader](rust/choices.rs) · [Full order reader](rust/orders.rs) · [Direct checks](check.py) · [Output](results/Execution.txt)

~~~sh
bin="$(mktemp -d)/summary"
rustc -Dwarnings --edition=2021 -O rust/summary.rs -o "$bin"
printf '%s\n' 'count 4 1 1,2,3 0111 1011 1100 0011 0110' \
  'pick 4 1 1,2,3 9 0111 1011 1100 0011 0110' \
  'locate 4 1 1,2,3 4,3,5,1,2 0111 1011 1100 0011 0110' | "$bin"
~~~

Count reports the total, the number of states, a bit mask for initially forced survivors and the first-choice counts. Here the mask 4 identifies C. A 1 in a quote word means mismatch. A dash is an empty list or empty word. The zero cases lost and extra refer to uncovered and redundant targets. Invalid format, size limit, arithmetic failure and out-of-range lookup are separate outcomes.

A subset stores which required omissions have already occurred. The Rust reader collects the omitted competitors of each test with a sole final owner. It marks that survivor as available in every superset of those omissions. The count then runs from the full omission set back to the start. To look up a path after earlier keeps, the reader reverses each extra slot multiplier contributed by a keep already handled.

**Overflow control.** Fourteen specialists and twenty empty quotes admit all 34! orders. The naive intermediate 20 × 34! exceeds an unsigned 128-bit word. The reader divides the child sum into quotient and remainder first and checks exactness. The stress test exercised 1,048,576 states, recovered the last label and rejected the next one. There were four large cases, five edge checks and 18 malformed inputs per build.

The direct grid has 4,490 tables with caps. For 0–3 visible items it spans at most 5, 5, 4, 3 quotes respectively, with each cap from zero through one above the item count. Of 44,790 target masks, 8,229 are possible, 17,098 fail coverage and 19,463 are covered but redundant. Two builds of each reader compared 55,462 legal schedules and the contributions of 30,670 feasible fixed logs. The index lookup rejected 76,018 other orders against attainable targets. The five-quote exercise was additional.

[Browser checks](results/Browser.txt) tested 1,568 proposed lists, 1,272 schedules and 1,392 outside lookups plus five viewport widths. The web page uses a separate calculation and runs offline.

## Local replay

Open index.html directly. For the full replay use Python 3.11+, Lean 4.37.0-rc1 with leanexport, leanchecker and lean4lean, Rocq 9.3.1 with its standard library and rocqchk, and rustc 1.99.1. No third-party Rust crates are required.

~~~sh
python3 -B verify.py --only contract
python3 -B verify.py --dual --mutate
python3 -B check.py
python3 -B crosscheck.py
~~~

The second command checks assumptions and tries altered definitions in temporary copies. Both Lean readers receive one export. Rocq checks its separate proof terms. Shared bodies and finite agreement tests can expose translation mistakes. Reading the two primitive dictionaries and deciding whether they model your question remain human jobs.

Use `python3 -B check_receipt.py` for the handoff controls. A mathematically established count of zero is a positive result of verification. A crash or incomplete replay is not evidence of a zero count.

## Unresolved

Which before-and-after relations are recoverable in every compatible order? Are all order constraints pairwise?
