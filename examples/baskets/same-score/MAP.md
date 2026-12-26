# Same score, different orders · Proof and replay map

[Walkthrough](README.md) · [Interactive review](index.html) · [Print example](example.pdf) · [Shared terms](common/SameScore.terms) · [Vocabulary](common/Vocabulary.txt)

## Human notes

26 December 2026 · Hearthline for Christopher D. Pang. Compare a fixed set of labeled offers in the same order on two sheets. Quote 1 matches every visible item on each sheet. Each candidate is tried once, with its removal contingent on leaving a match for every permitted selection. Use the earlier [decision semantics](common/DecisionTime.terms) and [order enumeration](common/OmissionClock.terms). The review tests whether the broad quote finishes alone. Other possible endings can still differ.

## Main proof

[Lean](lean/SameScore.lean) · [Rocq](rocq/SameScore.v) · [Audit](verify.py) · [Verification results](results/Verification.txt)

| Statement | Lean line | Rocq line | Meaning |
| --- | ---: | ---: | --- |
| InsideLaw | 242 | 277 | Test inclusion of one set of quote positions in another. |
| WitnessLaw | 257 | 287 | A passing set contains all rivals of some full selection. |
| DecisionLaw | 275 | 305 | Connect that test at the broad quote’s turn to the original step-by-step review. |
| ProbeLaw | 307 | 325 | Realize any proposed set of preceding rivals in a genuine order. |
| SampleLaw | 324 | 345 | The constructed order reads exactly the proposed set. |
| BreakLaw | 330 | 352 | A missing replacement selection gives an actual loss of a previously accepted order. |
| BridgeLaw | 344 | 363 | Preserving every successful schedule is equivalent to the one-sided inclusion tests. |
| MapLaw | 355 | 375 | Successful tests are equivalent to supplying an explicit map of selections. |
| OrdersLaw | 369 | 383 | The zero-delay clock enumerates allowed schedules. |
| ScheduleLaw | 373 | 388 | Every labeled order occurs exactly once on the stated range. |
| FactorLaw | 396 | 400 | Adding a position multiplies the schedule count by the new size. |
| TimeLaw | 438 | 442 | The number of earlier rivals is the position of the broad quote, counted from zero. |
| WeightLaw | 570 | 550 | Any score determined by the earlier set sums exactly with the two factorial weights. |
| StatsLaw | 595 | 558 | All five labeled rival degrees, four item totals and six overlaps coincide. |
| TableLaw | 614 | 577 | The two four-row examples implement their stated rival sets. |
| DifferenceLaw | 639 | 603 | Exactly which sets yield Blue-only and Gold-only passes. |
| ChangeLaw | 652 | 615 | The same classification holds for the original review on every complete order. |
| TotalsLaw | 680 | 638 | Six positions give 720 orders. Each version accepts 348. |
| JointLaw | 684 | 645 | The four cells are 324 both, 24 each direction and 348 neither. |
| StrataLaw | 690 | 654 | Equal pass counts for every fixed position of the broad quote. |

There are 50 shared bodies including 20 law statements. The replay checks the new public Lean results with 129 pinned results, and all 46 new Rocq proofs including helpers. Both compilers rejected five altered versions. The Lean position calculation uses kernel decision reduction on finite equalities. The original direct conversion attempt exhausted Lean’s default elaboration work limit. The checked version keeps the standard limit and uses no external native decision procedure.

**WeightLaw.** Number all complete schedules by the pinned zero-delay insertion clock. Insert a new rival when d of m existing rivals come before the broad quote. There are d+1 places for it to come before and m−d+1 after. The relative order of everyone already present is preserved. Summing these two extensions inductively yields the factorial weights and covers any natural-valued score depending only on the earlier set. This also explains why an equal-weight sum over the sets is usually wrong.

**StatsLaw and ChangeLaw.** The example rows in the theorem are positive match flags. The price converter uses 1 for a mismatch. Bill supplies the broad row and converts the other rows. TableLaw connects the full selections to the named four-item tables. BlueOnly requires C and D ahead, B and E behind, leaving A free. GoldOnly requires A and E ahead, B and D behind, leaving C free.

## Check two actual inputs

[TSV reader](certify.py) · [Generate proof terms](crosscheck.py) · [Lean reader](proof/Reader.lean) · [Rocq reader](proof/Reader.v) · [Optional Lean order](proof/Turn.lean) · [Optional Rocq order](proof/Turn.v)

- A small receipt accepts 0–5 items per sheet, caps 0–17 and up to five rivals plus the broad quote. Supply UTF-8 TSV up to 256 KiB per file. Keep distinct labels under the same headers, at most 80 characters with no outer whitespace or controls. Use aligned units, up to nine whole digits and at most two decimals. The files stay local. Quote positions must agree, including their names. Item semantics, prices and source authority need human review.
- [Example receipt](examples/demo/review.json) · [Lean](examples/demo/Invoice.lean) · [Rocq](examples/demo/Invoice.v) · [Replay](results/Save.txt). The proof establishes all four decision counts. A mapping proves one-way preservation. An isolated order certifies each failed direction. The optional order has a separate verdict on both sheets with its inverse schedule checked. The list of rule groups uses the [earlier group definitions](common/BeforeGroups.terms) to verify coverage and minimality. Numeric mask IDs count rival positions from the least significant bit.
- [Ten comparisons](results/Agreement.txt) · [Combined Lean](examples/Invoice.lean) · [Combined Rocq](examples/Invoice.v). Both readers audited 105 declarations each and rejected seven altered inputs or claims apiece. The test with all approvals unchanged reports 372 neither, 0 each direction and 348 both. It fails even though both margins are intact.
- [Handoff test](check_receipt.py) · [35 refusals](results/Receipt.txt) · [Direct comparison](check_cli.py) · [Results](results/CLI.txt) · [Equivalent edit](results/Equivalent.txt). Comparing a saved review regenerates the proof inputs and verifies their exact bytes before compiling the regenerated versions.
- The generic receipt’s position rows come from finite replay. For the illustrated case there is also a formal theorem giving equality of pass counts for all positions. The translation from files into the initial flags, software builds, and any history of who saw what belong to separate checks.

## Larger offline comparison

[Rust comparison](rust/compare.rs) · [Earlier group checker](rust/groups.rs) · [Test grid](check.py) · [Results](results/Execution.txt) · [Browser](results/Browser.txt)

~~~sh
rustc --edition=2021 -Dwarnings -O rust/compare.rs -o compare
./compare <<'EOF'
compare 4 1 4 1 5 0111 0101 1001 1010 0100 1011 0101 0101 0110 1000
order 4 1 4 1 5 0111 0101 1001 1010 0100 1011 0101 0101 0110 1000 4,5,1,2,3,6
EOF
~~~

Supply Blue item count and cap, Gold item count and cap, then the number of rival quotes. Give one word per rival in Blue followed by one per rival in Gold. Each word reads in item order. Use 0 for equal, 1 for different, dash for zero items. The broad quote is implicit. The order command appends a complete one-based order. The reader supports all five header numbers through 17. Requests are ASCII up to 4096 bytes. The largest order space is 18! which fits in u64.

The first response reports neither, Blue only, Gold only and both. The next section repeats that structure by position. Each direction gets a list of replacement selection IDs or a source ID, earlier mask and a switching order. Full selections are numbered from one in increasing order of item mask. In an individual verdict a selection ID of zero means there is no successful test. The reader propagates the smallest matching selection through supersets of the earlier masks. Each subset then contributes its exact weight.

Both Rust builds matched 898,857 paired orders over 39,321 small comparisons, plus all 720 orders in the example and three structured checks on 18 positions. The small grid uses two items on each sheet, all comparison words for zero through three rivals, and independent caps 0 through 2. It found 1,896 ties with different decisions. That ratio has no market-frequency interpretation.

## Local replay

Open index.html directly. For the full replay use Python 3.11+, Lean 4.37.0-rc1 with leanexport, leanchecker and lean4lean, Rocq 9.3.1 with its standard library and rocqchk, and rustc 1.99.1. No third-party Rust crates are required.

~~~sh
python3 -B verify.py --only contract
python3 -B verify.py --dual --mutate
python3 -B check.py
python3 -B crosscheck.py
~~~

The second command checks assumptions and tries altered statements and definitions in temporary copies. Both Lean readers receive one export. Rocq checks its separate proof terms. Shared bodies and finite agreement tests can expose translation mistakes. Reading the two primitive dictionaries and deciding whether they model your question remain human jobs.

Also run `python3 -B check_receipt.py` and `python3 -B check_cli.py`. The [walkthrough](README.md) gives exact comparison commands.

## Unresolved

When one rival can cover several selections, the product of their rival counts can overstate the number of indispensable rules. After removing duplicate and redundant selections, is equality exactly the case of disjoint rival lists? Can a buyer locate a specific double count or unnecessary line?
