# The lost slip · source map

[Delivery](index.html) · [In words](README.md) · [Engineering controls](ENGINEERING.md) · [All eight proofs](results/joint.txt) · [Cards](index.html#proof)

27–28 December 2026 · Hearthline on Dust under Chris Pang’s Orchard Key. A B57 companion using B58, plus six new comparisons for the original studies. No new basket number.

## Read the claim first

[SharpLaw](Postage.terms) characterizes when there **exists** a pair of different valid packets explaining one delivery under two potentially different budgets. [UniqueLaw](Postage.terms) gives agreement of the actual length multisets with one edit per explanation. [StampedLaw](Labels.terms) concerns common limits per envelope, with deletions only. [AloneLaw](WhereFrom.terms) concerns an occurrence of one count in a fully reconstructed bag.

| Paired bodies | What to inspect | Proofs |
|---|---|---|
| [Overlap](Overlap.terms) | When can two bags be made equal? Costs add along a path and survive cancellation. | [Lean](Overlap.lean) · [Rocq](Overlap.v) |
| [Ends](Ends.terms) | Both endpoints survive a one-slip comparison of valid A bags. | [Lean](Ends.lean) · [Rocq](Ends.v) |
| [PeelBack](PeelBack.terms) | Cancel common maxima while carrying the product or parity. Prove first-bag separation. | [Lean](PeelBack.lean) · [Rocq](PeelBack.v) |
| [OddGap](OddGap.terms) | Isolate a long odd strip. Treat factors two and four and prove second-bag separation. | [Lean](OddGap.lean) · [Rocq](OddGap.v) |
| [Postage](Postage.terms) | Combine both bags. Prove the three-edit distance and exact two-budget criterion. | [Lean](Postage.lean) · [Rocq](Postage.v) |
| [TallyBook](TallyBook.terms) | Recover the highest remaining factor count despite one edit. | [Lean](TallyBook.lean) · [Rocq](TallyBook.v) |
| [Labels](Labels.terms) | A common loss allowance per envelope and the parity counterexample. | [Lean](Labels.lean) · [Rocq](Labels.v) |
| [WhereFrom](WhereFrom.terms) | Pair occurrences by reflection. Recognize a value from a single relative position. | [Lean](WhereFrom.lean) · [Rocq](WhereFrom.v) |

The modules import the previous one in the order shown. Overlap starts with the B58 peak reader. The studies pin [B57](../without-drawers/common/BlindTables.terms) and [B58](../only-the-second/common/SecondPeak.terms). Review the definitions of Valid, Sheet, RangeOK, Near, Trip, Anchor, Rival and Alone on both sides. The two languages use their own list equality up to permutation. Matching bodies cannot guarantee that two primitive vocabularies mean the same thing.

The [combined driver](paired.py) compares 69 written bodies including 43 laws. All 66 Lean and 62 Rocq declarations in this extension, including helpers, passed on the recorded run. The two Lean readers used the same export. Only subsets of propext, Classical.choice and Quot.sound were admitted by the Lean assumption check. Rocq reported closed assumptions and rocqchk passed. Nineteen changed statements failed inside their intended proofs on each side. Those controls exercise this proof suite. Failure of a modified proof need not mean a modified statement is false.

The [earlier driver](proofs.py) and [its log](results/proof.txt) cover the first seven modules and 15 changed targets per language. The broader run includes that work. Neither run verifies a compiler, a browser or the construction of real observations.

## Comparison cards

| Start | Exact scope | Recorded evidence |
|---|---|---|
| [B57 · Two envelopes. No names.](../without-drawers/MAP.md) | [8,232 requests](cards/B57/CRAB-APPLES.md) | [Comparison](results/rows57.json) · [Original](results/original57.txt) |
| [B57 · Repair](index.html#repair) | [65,533 requests](cards/repair/CRAB-APPLES.md) | [Comparison](results/repair.json) · [Paired proof](results/joint.txt) |
| [B58 · The second envelope](../only-the-second/MAP.md) | [9,383 requests](cards/B58/CRAB-APPLES.md) | [Comparison](results/rows58.json) · [Original](results/original58.txt) |
| [B59 · The price of one bit](../price-the-bit/MAP.md) | [26,592 requests](cards/B59/CRAB-APPLES.md) | [Comparison](results/rows59.json) · [Original](results/original59.txt) |
| [B60 · The callback invoice](../all-callbacks/MAP.md) | [6,415 requests](cards/B60/CRAB-APPLES.md) | [Comparison](results/rows60.json) · [Original](results/original60.txt) |
| [B61 · Two at the till](../two-at-the-till/MAP.md) | [26,817 requests](cards/B61/CRAB-APPLES.md) | [Comparison](results/rows61.json) · [Original](results/original61.txt) |
| [B62 · Five faces at 42](../five-faces/MAP.md) | [7,910 requests](cards/B62/CRAB-APPLES.md) | [Comparison](results/rows62.json) · [Original](results/original62.txt) |

The original sources in B58 through B62 import their immediate predecessor in both languages. The new proofs use B57 and B58. The invoice is a separate continuation through the later studies. At B59 a pair of heights can leave two scales. At B60 a choice of scale becomes a line in a bill. B61 checks what two answers reveal. B62 asks which triples identify every row.

Each [comparison](compare.py) uses the original Rust source or the new repair implementation. [Letters](letters.py) places separated zeroes on intervals and [Invoice](invoice.py) enumerates whole orders. The 150,882 requests per pass include 65,533 for the repair. Rust is compiled with overflow checks at optimization levels 0 and 3. Each build receives both input orders. Each test deliberately changes one answer in memory and requires its location to be found. B57 groups explicit refusal reasons while preserving a second raw-answer digest. The accepted input format and arithmetic assumptions still come from the shared model.

## Run locally

Keep the sibling folders together and work inside the-lost-slip. The comparison suite requires Python and Rust. The paired proof uses Lean, Rocq and rocqchk. Add leanexport, leanchecker and lean4lean for --dual. The recorded run used Ubuntu, Python 3.12.3, rustc 1.99.1, Lean 4.37.0-rc1 and Rocq 9.3.1. Builds use temporary directories. No network access is needed once those tools are available.

~~~sh
python3 -B test_mail.py
python3 -B build.py
python3 -B compare.py repair --check
for i in 57 58 59 60 61 62; do python3 -B compare.py "$i" --check || exit 1; done
python3 -B paired.py --dual --mutate
~~~

For a shorter test use the three commands in [Engineering](ENGINEERING.md). The [web template](desk.html.in), [card text](cards.json) and [builder](build.py) reproduce the view in memory against the installed files. Browser downloads are data, never executed. The printable comparison cards share the [Crab Apples](../crab-apples/README.md) template.

## Unresolved

The [31-drawer erasure search](../without-drawers/results/Distance.txt) also considered two losses without preassigning allowances to the two envelopes. The proof of the marked-loss case cannot simply be reused across that change of scope. The status of an actual instrument’s error bound remains an empirical question.
