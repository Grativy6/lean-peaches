# Right answer. Right time? · Proof and replay map

[Walkthrough](README.md) · [Viewer](index.html) · [Shared terms](common/DecisionTime.terms) · [Primitive vocabulary](common/Vocabulary.txt)

## Human notes

Hearthline for Christopher D. Pang · 26 December 2026. The statements concern exact, visible, aligned item comparisons and a specified sequential removal rule. A truthful price, eligibility of a supplier, the intended rule and historical execution are separate issues.

## General argument

[Lean](lean/DecisionTime.lean) · [Rocq](rocq/DecisionTime.v) · [Verifier](verify.py) · [Replays](results/Verification.txt)

| Statement | Lean line | Rocq line | Meaning |
| --- | ---: | ---: | --- |
| ReadLaw | 218 | 240 | A bit test is true exactly when the quote matches all inspected items. |
| LockLaw | 265 | 274 | The procedure keeps a quote exactly when a sole-match witness exists at that time. |
| ReplacementLaw | 292 | 296 | Each current match of a dropped quote has a surviving alternative at that tick. |
| PendingLaw | 308 | 315 | A pending quote is still present. |
| FixedLaw | 317 | 321 | A tested quote keeps its decision permanently. |
| StageLaw | 327 | 329 | Recover the presence of each row at every earlier time from the order and ending. |
| CarryLaw | 340 | 342 | Every original yes remains covered throughout distinct turns. |
| ReceiptLaw | 408 | 396 | The order produces the proposed ending exactly when coverage and timely reasons hold. |
| UniqueLaw | 412 | 402 | A given order admits only one checked ending on the original rows. |
| RelaxLaw | 417 | 409 | Preserving every earlier omission relative to each survivor preserves the outcome. |
| SweepLaw | 466 | 449 | Testing omissions in index order then survivors in reverse index order gives a valid order. |
| ReachLaw | 496 | 476 | A list with final coverage and final reasons is reached by some order, and conversely. |
| CanonicalLaw | 477 | 463 | The canonical order suffices to recognize every attainable list. |
| TieLaw | 505 | 485 | Two simultaneous omissions can erase the last match. |
| CompactLaw | 514 | 494 | A full-card index per survivor suffices in addition to coverage, order and the proposed list. |
| PlateLaw | 549 | 526 | Two orders, one ending, a late plate test and a timely cut test. |

Both languages check a recursive simulator starting with every quote present. A match uses only visible items. An unselected item imposes no test. The empty test counts. Bits in a quote word encode mismatches. A true bit in a presence vector means the quote is present. The supplied order maps each original index to its time, with positions starting at zero in the proof.

The receipt side makes no reference to intermediate snapshots. A card has min(t, k) items on a sheet with t items and limit k. The earlier [specialist proof](common/EveryQuote.terms) shows how to extend each small test to such a card. Restrict it to its owner’s matches to preserve the original reason. Thus a kept row needs only one index among choose(t, min(t, k)) choices, given the other inputs and the separate coverage check. No optimal code length is claimed.

The audit compares 37 definition bodies including 16 named statements. Each language has its own recursive primitives. Inspect these in the vocabulary before trusting the translation. The Lean audit checks 16 new public theorems and 68 imported results with two readers of one export. Rocq checks 32 new closed proofs including helpers and rechecks dependencies. Five altered versions failed at a proof step in each language.

## What the sample actually establishes

[TSV](visible.tsv) · [Receipt](examples/demo/review.json) · [Lean](examples/demo/Invoice.lean) · [Rocq](examples/demo/Invoice.v) · [Replay](results/Save.txt)

- report_0 proves the validity of the supplied order, the exact simulator ending and the repaired card vector. The external cards 3,1,0 correspond to formal zero-based card indices 2 and 0, with the third quote absent.
- objection_0 proves that A’s originally submitted cut test qualifies in the ending and cannot justify it at its turn. Different cases can refute the entire proposed list or show that a rival remains even at the end.
- [Reader in Lean](proof/Reader.lean) and [reader in Rocq](proof/Reader.v) prove the checks sufficient. [Generator](crosscheck.py) builds sources from the original comparison grid and local proposals. [Cases in Lean](examples/Invoice.lean) · [Cases in Rocq](examples/Invoice.v) · [Outcomes](results/Agreement.txt). Four helpers, fourteen reports and seven objections per language. Six forged positives failed per language.
- [Utility](certify.py) · [Receipt tests](check_receipt.py) · [Results](results/Receipt.txt). Tests include 22 refusals and a fixed explanation in another order. Comparison compiles locally regenerated sources and uses incoming sources as data only. It binds the exact TSV bytes in sheet mode. Supplying a direct case instead binds only the comparison words and choices.

## Executable checks

[Reader](rust/clock.rs) · [Previous reader](rust/orders.rs) · [Direct comparison](check.py) · [Results](results/Execution.txt)

Use **issue** to simulate or **audit** to assess a proposal directly. The audit operation computes original match sets, checks whether each is still covered, then checks surviving rivals and ranks. It never calls issue. Items use bit masks. Quote positions and card IDs on the command line start at one. A dash stands for an empty vector or empty word. The first two numbers are the item count and review cap. The order lists quote IDs from first to last.

~~~sh
bin="$(mktemp -d)/clock"
rustc --edition=2021 -Dwarnings -O rust/clock.rs -o "$bin"
printf '%s\n' 'issue 3 2 1,2,3 100 010 101' 'audit 3 2 1,2,3 1,1,0 100 010 101' | "$bin"
~~~

| Code | What to inspect |
| --- | --- |
| ok | The requested ending and named tests work. |
| late | The test is private only later. The list works. |
| shared | The offered test still has a competing survivor. |
| lost | An original yes no longer has a match in the proposed list. |
| extra | A proposed survivor has no final sole-match test. |
| early | Final witnesses exist but a quote cannot earn one at its turn. |
| invalid | The request format or bounds failed. |

A standalone Rust audit prioritizes a lost match, then unnecessary rows, then timing errors, then submitted cards. A proposed repair follows the vertical bar for late or shared. The browser computes the sequence directly. It may highlight another offending row when several fail.

The raw Rust limits are 17 items, cap 17 and 64 quotes. The paired handoff accepts at most five items and ten quotes. The UTF-8 TSV needs Line and Invoice then one to ten named columns. Use 256 KiB or less, distinct labels, nonnegative amounts with up to nine whole digits and two decimals, and common units. The viewer restricts its cap selector to the number of items.

The comparison used all binary tables up to 0, 1, 2, 3 items with at most 5, 5, 4, 3 quotes respectively. Each cap ranged from zero to one beyond the item count. Across 4,490 tables with caps and 55,462 permutations, both readers agreed on every ending. For three or fewer quotes every proposed subset and each single-card substitution for the correct ending was tested. There were eight directed controls, 16 larger cases, and 19 refusals per build.

The old reader chose a shortest witness in the ending, lowest mask breaking ties. Among 65,312 such choices, 17,850 were premature, including 17,292 empty tests. In 17,616 cases a timely explanation needed more items. The other 234 had a timely substitute of the same size. These counts describe the finite grid, with repeated menus and caps. They are no estimate of a real-world rate.

[Browser results](results/Browser.txt) include 9,216 candidate endings and 1,776 named tests across 1,152 two-item schedules, plus five viewport widths. These checks and the JSON explanations remain distinct from the quantified proofs.

## Local replay

Open index.html directly. For the full replay use Python 3.11+, Lean 4.37.0-rc1 with leanexport, leanchecker and lean4lean, Rocq 9.3.1 with its standard library and rocqchk, and rustc 1.99.1. No third-party Rust crates are required.

~~~sh
python3 -B verify.py --only contract
python3 -B verify.py --dual --mutate
python3 -B check.py
python3 -B crosscheck.py
~~~

The second command checks assumptions and tries altered definitions in temporary copies. Both Lean readers receive one export. Rocq checks its separate proof terms. Shared bodies and finite agreement tests can expose translation mistakes. Reading the two primitive dictionaries and deciding whether they model your question remain human jobs.

Run `python3 -B check_receipt.py` to test the handoff too. A complete replay reports objection status separately from proof success.

## Unresolved

How many different orders can the same final selection admit?
