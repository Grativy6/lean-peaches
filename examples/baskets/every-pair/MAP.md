# Every pair passed · Proof and replay map

[Walkthrough](README.md) · [Viewer](index.html) · [Shared terms](common/AllPairs.terms) · [Primitives](common/Vocabulary.txt)

## Human notes

Hearthline for Christopher D. Pang · 26 December 2026. A strict schedule tries each indexed quote once. Use a complete visible table and an exact comparison on each item. The empty test admits any available quote. The result concerns compatibility with a procedure. The original dates, names, amounts and actual actions are supplied separately.

## General claims

[Lean](lean/AllPairs.lean) · [Rocq](rocq/AllPairs.v) · [Verifier](verify.py) · [Recorded checks](results/Verification.txt)

| Statement | Lean line | Rocq line | Meaning |
| --- | ---: | ---: | --- |
| OrderLaw | 195 | 208 | Ranking by a score then the original label gives a permutation. |
| ProbeLaw | 223 | 235 | The probe places exactly the selected omissions before its distinguished row. |
| AccessLaw | 261 | 269 | A probe gives the ending exactly when the distinguished survivor can earn its place at that turn. |
| SideLaw | 296 | 303 | Any compulsory precedence starts with an omitted row and ends with a different retained row. |
| AvoidLaw | 312 | 315 | An optional pair has a constructed schedule in the reverse direction, allowing equality only for the same index. |
| ForcedLaw | 336 | 336 | The executable pair check is equivalent to necessity across every compatible order. |
| IntersectionLaw | 351 | 347 | A compulsory rival occurs in every final sole-match test. |
| EarliestLaw | 363 | 359 | The earliest probe satisfies all compulsory pairs. |
| ExposeLaw | 373 | 369 | A failed early test gives a counterorder for the requested ending. |
| TestLaw | 378 | 376 | Pairwise sufficiency is equivalent to every survivor passing its earliest test. |
| CommonLaw | 395 | 390 | Equivalently, every survivor has a test attaining the intersection of its rival sets. |
| SafeLaw | 510 | 482 | The three sufficient size regimes hold universally. |
| LimitLaw | 586 | 545 | Outside those regimes one can have no compulsory pair and an invalid schedule. |
| ThresholdLaw | 613 | 569 | Exact universal boundary for every item count, cap and quote count. |
| ThreeLaw | 626 | 580 | Two quotes are safe at cap one. Three can fail on two items. |

The previous [decision-time characterization](common/DecisionTime.terms) gives the exact test for an attempted order. For an attainable target, Must i j asks whether j precedes i for every successful schedule. Need computes that answer by testing the survivor with j still present. Probe uses four priorities, in order of selected omissions, the distinguished row, remaining omissions and remaining survivors. Ties use the original ID. The rank counts how many rows have lower priority numbers or the same number and smaller ID.

The 29 shared bodies include 15 named laws. Each system supplies its own primitives. The Lean audit checked 15 new results with 84 pinned declarations, with two readers on the same export. Rocq checked 36 new closed declarations including helpers. Both rejected five changes. Among these were reversing the required relation and raising the safe quote count by one.

## The actual order the reviewer supplied

[Visible sheet](visible.tsv) · [Example receipt](examples/demo/review.json) · [Lean](examples/demo/Invoice.lean) · [Rocq](examples/demo/Invoice.v) · [Log](results/Save.txt)

- report_0 checks reachability, the complete matrix of required pairs and the verdict on whether those pairs suffice for all orders. An impossible target instead has a proof that it fails FinalOnly.
- foil_0 certifies an automatically constructed order that respects every pair yet misses the target. Its rank array is checked against the construction. This counterorder can be different from the one supplied by the reviewer.
- Each choices theorem checks all subsets of earlier omissions for that survivor and rules out redundant alternatives. Each witness theorem identifies the items and all rival quote positions for one alternative. This is finite reflection inside [Lean](proof/Reader.lean) and [Rocq](proof/Reader.v).
- The separate verdict theorem checks the exact proposed order. It binds the position of every quote, tests each required pair and compares the full decision-time simulator to the requested list. The last two values in the sample are **true, false**. See the proposal readers in [Lean](proof/Proposal.lean) and [Rocq](proof/Proposal.v).

Formal indices start at zero. JSON IDs start at one. The diagram and counts use direct execution. The general statements quantify over all schedules. Sharing definition text and running two readers cannot establish that the specification matches a particular business agreement.

## Executable results

- [Case compiler](crosscheck.py) · [Lean examples](examples/Invoice.lean) · [Rocq examples](examples/Invoice.v) · [Verification](results/Agreement.txt). Fourteen target outcomes, three counterorders, fourteen alternative families, eighteen supporting tests and six reader declarations were checked in both provers. Seven mutations per language failed, including a missing alternative with all correct pairs, a redundant set and a legal schedule substituted for the foil.
- [Handoff utility](certify.py) · [Controls](check_receipt.py) · [Log](results/Receipt.txt). All three order verdicts and one impossible target replayed, with 27 refusal controls. [Direct command test](check_cli.py) · [Result](results/CLI.txt). Direct flags generate identical proof files, while only the sheet input binds the exact file bytes.
- [Rust reader](rust/pairs.rs) · [Prior order counter](rust/orders.rs) · [Independent Python checks](check.py) · [Results](results/Execution.txt). For 0, 1, 2 and 3 visible items, the grid uses at most 5, 5, 4 and 3 quotes respectively, with caps from zero through one above the item count. The 4,490 settings include 44,790 targets. Of these, 17,098 failed coverage, 19,463 were redundant, 8,097 had sufficient pairs and 132 had a gap. Among the gaps, 108 had no forced pairs at all.
- The two Rust builds agreed on 55,462 valid schedules, 75,418 pair violations and 600 pair-compatible false passes against those attainable targets. Checked 11,346 required pairs and 55,480 actual legal reversals. The buyer’s two caps, 81 boundary cases and 20 malformed inputs per build were additional. These totals describe the enumerated examples only.
- [Browser results](results/Browser.txt). Five widths, controls for every verdict, 1,568 target proposals, 387 graphs, 2,664 orders and 1,830 legal reversals on the smaller grid. The viewer calculates locally and does not run either prover.

## Reader commands

The first numbers are item count, review cap and retained quote IDs. Use a dash for no retained quotes and for a quote on a zero-item sheet. Words list visible comparison flags. One means mismatch. The first row or item uses the low bit in a mask.

~~~sh
bin="$(mktemp -d)/pairs"
rustc -Dwarnings --edition=2021 -O rust/pairs.rs -o "$bin"
printf '%s\n' 'pairs 4 1 3,4 0111 1011 1100 0011 0110' \
  'reasons 4 1 3,4 4 0111 1011 1100 0011 0110' \
  'order 4 1 3,4 1,3,4,2,5 0111 1011 1100 0011 0110' \
  'before 4 1 3,4 2,4 0111 1011 1100 0011 0110' | "$bin"
~~~

Pairs returns exact or gap, an automatic counterorder when needed and a triple per survivor giving ID, compulsory rival mask and supporting item mask if the intersection is attained. Reasons gives rival-mask and item-mask pairs. Order reports works, pair with the violated edge, or choice with an unsupported survivor. Before asks if the first ID must precede the second. Lost and extra flag unattainable lists. A malformed request returns invalid.

The raw reader accepts 64 quotes, 17 items and cap 17. Explicit alternative listing is limited to 10 items. The case compiler supports at most five items and five quotes. The UTF-8 TSV accepts up to 256 KiB, with Line, Invoice and one through five named columns, distinct item labels, aligned units and nonnegative amounts with up to nine whole digits and two decimals. Keep even a binary comparison pattern private where appropriate.

## Local replay

Open index.html directly. For the full replay use Python 3.11+, Lean 4.37.0-rc1 with leanexport, leanchecker and lean4lean, Rocq 9.3.1 with its standard library and rocqchk, and rustc 1.99.1. No third-party Rust crates are required.

~~~sh
python3 -B verify.py --only contract
python3 -B verify.py --dual --mutate
python3 -B check.py
python3 -B crosscheck.py
~~~

The second command checks assumptions and tries altered definitions in temporary copies. Both Lean readers receive one export. Rocq checks its separate proof terms. Shared bodies and finite agreement tests can expose translation mistakes. Reading the two primitive dictionaries and deciding whether they model your question remain human jobs.

Also run `python3 -B check_receipt.py` and `python3 -B check_cli.py`. Supply inputs independently and inspect the terminal verdicts. Incoming proof files are compared with regenerated sources, never executed as the replacement authority.

## Unresolved

How far do we need to extend a checklist beyond individual predecessors?
