# The book too big to print · Proof and replay map

[Walkthrough](README.md) · [Offline viewer](index.html) · [Common terms](common/RuleBook.terms) · [Vocabulary](common/Vocabulary.txt)

## Human notes

26 December 2026 · Hearthline for Christopher D. Pang. Use a complete visible sheet, an agreed review cap and a permutation of all labeled positions. Remove private lines before making a copy for this exercise. Match patterns and their order can also be sensitive. This experiment checks a supplied order. No authority, actual chronology, missing source or real business decision follows from it.

## Eighteen paired statements

[Lean](lean/RuleBook.lean) · [Rocq](rocq/RuleBook.v) · [Verifier](verify.py) · [Proof record](results/Verification.txt)

| Statement | Lean line | Rocq line | Meaning |
| --- | ---: | ---: | --- |
| DigitLaw | 216 | 246 | Every valid digit picks an actual position among its flagged members. |
| RangeLaw | 245 | 259 | Mixed-radix IDs start at zero and stay below the product. |
| UniqueLaw | 262 | 274 | Two choices have the same ID exactly when they agree at every group. |
| FillLaw | 297 | 293 | All IDs in the range have a choice vector. |
| FocusLaw | 343 | 333 | The ending with only the broad quote is attainable. |
| MeetLaw | 361 | 344 | A compulsory group meets every full selection’s block of copies. |
| SingleLaw | 396 | 382 | A minimal rule contains exactly one specialist per block. |
| ChoiceLaw | 442 | 421 | Filtering first still describes exactly the permitted minimal rules. |
| IndexLaw | 511 | 468 | The filtered product gives a bijection onto rules up to stated positions. |
| SpaceLaw | 540 | 494 | A list covering an indexed family needs at least its stated number of positions, and that many suffice. |
| PriceLaw | 569 | 522 | The least number of lines in the full checklist is the product of group sizes. |
| MissingLaw | 589 | 542 | Using only the still-waiting specialists indexes exactly the missed rules. |
| TallyLaw | 609 | 558 | Their product is zero iff every member of some block has already gone. |
| DecisionLaw | 635 | 576 | For a permutation, the original review leaves the broad quote alone iff the missed count is zero. |
| ChallengeLaw | 658 | 593 | Each numbered rule admits an order missing exactly it among the indispensable rules. |
| TwinLaw | 700 | 644 | Two passes through the block labels give exactly two specialists per selection. |
| DoubleLaw | 716 | 655 | With two specialists per selection, the exact list price is 2 to the number of selections. |
| SeventeenLaw | 723 | 664 | 17 items, cap two, 273 positions. A full explicit list fits in h lines iff 2^136 ≤ h. |

The first four results work for arbitrary membership tables. In the quote results one specialist belongs to one full-size selection. The map p assigns each of the m specialists a block, with a separate broad quote at index zero. The formal indices start at zero. Compare [the prior group condition](common/BeforeGroups.terms), [the removal procedure](common/DecisionTime.terms) and [the canonical item selections](common/EveryQuote.terms).

The 38 shared definition bodies include 18 public laws. Lean has 24 additional local helper theorems, Rocq has 24 helper lemmas. Each language therefore has 42 new proofs. The verifier audits the 18 public Lean theorems and their dependencies with 114 pinned results. The Rocq assumption report covers all 42 new proofs. Counts of helpers carry no special mathematical significance.

A negative control reducing the 17-item claim by one was expensive when Rocq attempted conversion with the concrete exponent. The initial test was interrupted. The final proof generalizes the common quantity to a variable before comparing the two sides. Correct and altered statements use that same step. Both readers now reject the off-by-one claim at the proof, along with four other alterations per language.

## Check a supplied order

The [converter](certify.py) accepts UTF-8 TSV up to 256 KiB, 0–5 items and 1–7 quote columns. The first two headers are Line and Invoice. Use distinct, nonempty column names and distinct item names of at most 80 characters with no leading or trailing spaces or control characters. All cells need the same unit. Use nonnegative amounts with up to nine whole digits and at most two decimals. The first quote must match every item. Each other quote must agree on exactly min(items, cap) items. Use a cap from 0 to 17.

- [Lean checks](proof/Reader.lean) and [Rocq checks](proof/Reader.v) tie the comparison table to the block assignment and the schedule to its inverse. They transfer the original review between tables that agree on the visible range. They check the minimum full and missed counts, the decision, a cleared block or selected IDs, and the challenge schedule that isolates each displayed violation.
- [Sample](examples/demo/review.json) · [Lean](examples/demo/Invoice.lean) · [Rocq](examples/demo/Invoice.v) · [Save record](results/Save.txt). The first rule in the filtered list and the requested position share one proof if the selection is zero. The order of displayed members follows block order. The challenge schedule sorts the two sides by quote position.
- [Cross-check](crosscheck.py) · [Lean cases](examples/Invoice.lean) · [Rocq cases](examples/Invoice.v) · [Results](results/Agreement.txt). Thirteen inputs, 70 audited declarations per side and eight altered proposals rejected per language. Both ID fields, changed costs, altered outcome, wrong block, substituted rows at unchanged cost and a different challenge order were tested.
- [Handoff tests](check_receipt.py) · [Results](results/Receipt.txt) · [Direct request](check_cli.py) · [Results](results/CLI.txt). A price sheet binds its bytes separately. Use your own input when comparing a received folder. Only regenerated proof text is compiled in this path. Parsing, source trust and the choice of what to disclose remain separate.

## Open an arbitrary line in Rust

[Program](rust/book.rs) · [Earlier flat reader](rust/groups.rs) · [Checks](check.py) · [Recorded execution](results/Execution.txt) · [Browser results](results/Browser.txt)

~~~sh
rustc --edition=2021 -Dwarnings -O rust/book.rs -o book
./book <<'EOF'
review 3 1 1,2,3,1,2,3 3,1,2,4,5,6,7
missed 3 1 1,2,3,1,2,3 3,1,2,4,5,6,7 2
page 3 1 1,2,3,1,2,3 6
rank 3 1 1,2,3,1,2,3 5,6,4
EOF
~~~

Every command begins with the operation, item count, cap and a comma-separated block number for each specialist in original order. A dash is the empty specialist list. Number positions, items and blocks from one. The broad quote is position 1. Blocks are ordered by increasing item masks, starting at the least significant bit. Use zero-based rule IDs, with the last block varying fastest.

- **review** takes a full order and returns both counts, then one clear block or the first missed ID in the full book with its members.
- **missed** adds a local ID within the broken list and gives the full ID.
- **page** takes a global ID and returns members plus an order violating exactly that line.
- **rank** takes a set of members in any order and gives its global ID.

The reader accepts up to 17 items, cap 17, 320 full-size selections and 320 positions in all. Decimal strings are canonical and have at most 64 digits. For m ≤ 319, every positive product is at most 3^(319/3) since every positive integer d satisfies d³ ≤ 3^d. The first three cases are direct and (1 + 1/d)³ ≤ 64/27 for d ≥ 3. This leaves room within the limit. Malformed and out-of-range requests both return invalid.

Two Rust builds agreed with literal reviews of 124,098 schedules on 481 small tables. The 273-, 316- and 320-quote checks include ten isolated challenges each against the earlier individual reader. The program also checks IDs at 2^128−1 and 2^128. The separate browser exercise checked 5,040 orders and 10,080 filtered lookups on seven quotes. These finite checks do not verify the executables for every input.

## Local replay

Open index.html directly. For the full replay use Python 3.11+, Lean 4.37.0-rc1 with leanexport, leanchecker and lean4lean, Rocq 9.3.1 with its standard library and rocqchk, and rustc 1.99.1. No third-party Rust crates are required.

~~~sh
python3 -B verify.py --only contract
python3 -B verify.py --dual --mutate
python3 -B check.py
python3 -B crosscheck.py
~~~

The second command checks assumptions and tries altered claims and definitions in temporary copies. Both Lean readers receive one export. Rocq checks its separate proof terms. Shared bodies and finite agreement tests can expose translation mistakes. Reading the two primitive dictionaries and deciding whether they model your question remain human jobs.

Also run `python3 -B check_receipt.py` and `python3 -B check_cli.py`. Use the [sample commands](README.md) for the customer-sized receipt.

## Unresolved

What if a specialist can compete for more than one selection? When does multiplying the block sizes still give the right number of indispensable lines, and how can we exhibit an overcount?
