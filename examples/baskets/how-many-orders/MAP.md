# How many orders fit? · Proof and replay map

[Walkthrough](README.md) · [Viewer](index.html) · [Common terms](common/OmissionClock.terms) · [Vocabulary](common/Vocabulary.txt)

## Human notes

Hearthline for Christopher D. Pang · 26 December 2026. These are labeled schedules. Identical prices do not merge two suppliers. The proposal fixes exactly which quotes were omitted, including their relative order. The order shown on the sheet is separate from the order tested.

## Formal argument

[Lean](lean/OmissionClock.lean) · [Rocq](rocq/OmissionClock.v) · [Verifier](verify.py) · [Replayed checks](results/Verification.txt)

| Statement | Lean line | Rocq line | Meaning |
| --- | ---: | ---: | --- |
| ReadyLaw | 214 | 228 | Once a sole-match reason exists, further omissions preserve it. |
| RiseLaw | 220 | 235 | Each survivor of an irreducible cover has a first eligible prefix. |
| TimedLaw | 233 | 249 | Timely evidence exists exactly when the required prefix comes before the survivor. |
| HistoryLaw | 260 | 269 | History under the removal procedure is equivalent to a rank assignment respecting those waits. |
| FrontLaw | 316 | 310 | The common mandatory prefix occupies the actual first positions. |
| InsertLaw | 411 | 377 | Insert the next survivor anywhere from its release point through the last slot. |
| ExtractLaw | 441 | 401 | Erase the most recently added survivor to recover a legal shorter order and a valid slot. |
| RestoreLaw | 468 | 422 | Reinserting at that slot restores every original position. |
| FactorLaw | 480 | 432 | Each new survivor multiplies the count by its available slots. |
| PositiveLaw | 484 | 435 | The product is positive, including the empty product. |
| CountLaw | 583 | 526 | Every label below the product constructs a legal order. Every legal order has exactly one such label. |
| IndexLaw | 592 | 536 | The bijection holds for histories under the actual decision rule given coverage and valid sorted waits. |
| FifteenLaw | 598 | 544 | Two omissions with waits 2, 1, 0 give 15. |
| TenLaw | 600 | 547 | Two omissions with waits 2, 2, 0 give 10. |
| SortingLaw | 603 | 550 | Processing waits 0, 1 in that order admits an invalid label even though the raw product is four. |

Rows 0 to b−1 are omitted in that sequence. The next n rows are the survivors in decreasing wait order. A schedule maps every row to its time and uses each position once. Agreement is pointwise on labeled rows, so irrelevant outputs beyond the last row never multiply the count. Arithmetic is over natural numbers. Positive slot widths make all divisions in the reconstruction legitimate. Repeated division works from the last survivor back to the first.

The numerical product counts schedules under the supplied waits. The bridge to the buyer’s question requires the separate coverage, release and sorting hypotheses. [Decision time](common/DecisionTime.terms) establishes the exact connection between a timed witness and the sequential operation. The common audit compares 35 bodies including 15 laws. The primitive recursion headers are reviewed separately. Two Lean readers checked the same export of 15 named results with 84 pinned results. Rocq checked 33 proofs including helpers. Five mutations failed in each language.

## A concrete receipt

[Visible sheet](visible.tsv) · [JSON](examples/demo/review.json) · [Lean](examples/demo/Invoice.lean) · [Rocq](examples/demo/Invoice.v) · [Log](results/Save.txt)

The example orders original columns internally as D, E, A, B, C. The proof checks a permutation, verifies first waits against that rearranged table, checks the product and supplies an enumeration. The second theorem pairs ID 11 with original-row positions 3, 4, 1, 0, 2. Reading those as times gives D, C, E, A, B. Quote IDs in the command start at one. Schedule IDs and formal positions start at zero.

- [Reader in Lean](proof/Reader.lean) · [Reader in Rocq](proof/Reader.v). A failing selection has either an originally supported test with no remaining match or a redundant survivor. Each prevents every proposed schedule.
- [Generator](crosscheck.py) · [Lean cases](examples/Invoice.lean) · [Rocq cases](examples/Invoice.v) · [Combined checks](results/Agreement.txt). Thirteen inventories, 24 sampled labels and four reader theorems in each language. All six forged inputs failed, including a real schedule with the wrong label.
- [Utility](certify.py) · [Handoff tests](check_receipt.py) · [Results](results/Receipt.txt). The comparison creates fresh proofs from the separate inputs. Two positive cases and a zero count passed alongside 26 refusal controls. Sheet mode binds exact visible bytes. Flag mode omits them.

Supply UTF-8 TSV up to 256 KiB. Put Line and Invoice first, followed by one to six named quote columns. Use up to five visible items with aligned units, distinct labels and nonnegative values up to nine whole digits and two decimals. Each quote word lists mismatches left to right. There is no hidden part in this experiment. The flag mode also supports an empty table. Zero items use a dash per quote. Review caps can reach 17, with no extra effect beyond the item count.

## What was executed

[Rust](rust/route.rs) · [Earlier Rust counter](rust/orders.rs) · [Independent Python tests](check.py) · [Results](results/Execution.txt) · [Browser](results/Browser.txt)

~~~sh
bin="$(mktemp -d)/orders"
rustc --edition=2021 -Dwarnings -O rust/route.rs -o "$bin"
printf '%s\n' 'count 4 1 4,5 0111 1011 1100 0011 0110' \
  'pick 4 1 4,5 11 0111 1011 1100 0011 0110' \
  'locate 4 1 4,5 4,3,5,1,2 0111 1011 1100 0011 0110' | "$bin"
~~~

The raw reader accepts up to 34 quotes and 17 items. It scans admissible item subsets to find first waits, then computes the count or one label without listing permutations. A triple in count output is quote ID, required omissions and test mask, separated by colons. The first item uses the low bit. An invalid format, a schedule outside the branch and an impossible ending have different outputs.

On all binary tables of 0–3 items with respectively up to 5, 5, 4 and 3 quotes, and caps from zero to one above the item count, the two profiles checked 4,490 table and cap combinations. The 149,362 omission sequences split into 30,670 feasible, 89,843 uncovered and 28,849 redundant. Checked every one of 55,462 legal schedule labels and 1,302,088 outside lookups. The direct five-quote example was additional. Fourteen stress cases included the last of 34! schedules. Eighteen invalid formats failed per build.

The browser sums the products for each ordering of the specified omissions to display the count with order forgotten. It uses at most six quotes. Its separate permutation check covers 3,398 branches, 1,272 schedules and 4,284 rejected lookups. The conditional product for one fixed log is the general theorem. The execution rates, the receipt’s display fields and parsing are tested computations.

## Local replay

Open index.html directly. For the full replay use Python 3.11+, Lean 4.37.0-rc1 with leanexport, leanchecker and lean4lean, Rocq 9.3.1 with its standard library and rocqchk, and rustc 1.99.1. No third-party Rust crates are required.

~~~sh
python3 -B verify.py --only contract
python3 -B verify.py --dual --mutate
python3 -B check.py
python3 -B crosscheck.py
~~~

The second command checks assumptions and tries altered definitions in temporary copies. Both Lean readers receive one export. Rocq checks its separate proof terms. Shared bodies and finite agreement tests can expose translation mistakes. Reading the two primitive dictionaries and deciding whether they model your question remain human jobs.

Run `python3 -B check_receipt.py` for handoff controls. The portable case compiler deliberately compares small counts against every permutation. Large counts above its limits belong to the standalone reader.

## Unresolved

Can we replace the sum over omission orders by a computation over subsets and still recover the exact count?
