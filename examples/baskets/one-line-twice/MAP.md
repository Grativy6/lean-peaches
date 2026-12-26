# One line twice · Proof and replay map

[Walkthrough](README.md) · [Viewer](index.html) · [Single-page example](example.pdf) · [Common statements](common/Overcount.terms) · [Vocabulary](common/Vocabulary.txt)

## Human notes

Hearthline for Christopher D. Pang · 26 December 2026. The input is a finite ordered family of masks on labeled rival positions. The user chooses what constitutes a match. Preserve duplicates if auditing that product. This study checks an explicit flat list of “somebody from this group before the broad quote” rules. A program can evaluate the same decision in another representation.

## Main results

[Lean](lean/Overcount.lean) · [Rocq](rocq/Overcount.v) · [Verifier](verify.py) · [Proof results](results/Verification.txt)

| Statement | Lean line | Rocq line | Meaning |
| --- | ---: | ---: | --- |
| NameLaw | 188 | 205 | The gathered group contains just the names chosen on actual rows. |
| DeleteLaw | 213 | 228 | Inclusion-minimality is equivalent to losing coverage on every single deletion. |
| CoverLaw | 252 | 248 | A group meets all rows precisely when a selection exists inside it. |
| EmptyLaw | 264 | 259 | The product is zero exactly when a row has no rival. |
| UnionLaw | 288 | 276 | The union of any full choice meets every row. |
| FibreLaw | 302 | 293 | Choosing inside a minimal group is equivalent to producing it. |
| MultiplicityLaw | 312 | 303 | Restricted choices enumerate the occurrences of a minimal group bijectively. |
| RangeLaw | 322 | 313 | Every minimal line has a representative below the full product. |
| BoundLaw | 355 | 347 | The product provides enough positions for a complete explicit listing. |
| BuildLaw | 375 | 368 | One shared rival and one alternative give a specific redundant choice pair. |
| ReadLaw | 411 | 385 | Any such pair forces a shared rival with an alternative. |
| DetectLaw | 415 | 412 | A pair exists precisely at a positive product with such a crossing. |
| TwoLaw | 424 | 422 | The two groups agree or the first is nonminimal. |
| ShortLaw | 443 | 449 | A complete listing can drop a position when the witness exists. |
| IndexLaw | 481 | 484 | Without a crossing, the product indexes the minimal groups bijectively. |
| ExactLaw | 512 | 537 | The exact price criterion includes empty blocks and repeated forced singletons. |
| SaveLaw | 533 | 554 | Any strict savings admit a two-ID witness, and conversely. |
| ReducedLaw | 544 | 564 | On inclusion-incomparable rows, exactness is equivalent to disjointness. |
| ReviewLaw | 592 | 606 | Meeting every rival list has the original procedural meaning of a compulsory group. |
| MinimalLaw | 624 | 631 | Minimality in these sets coincides with the earlier indispensable rule on the actual quote positions. |

The main module has 37 shared definition bodies and 20 public law statements. The Lean replay checks those results with 167 pinned results. Rocq checks 44 new proofs including helpers. Five altered statements or definitions were rejected per language. See [RuleBook](common/RuleBook.terms) for the original choice numbering, [SameScore](common/SameScore.terms) for the full rival sets and [BeforeGroups](common/BeforeGroups.terms) for the earlier timing rule.

**Exact price.** Lists requires every minimal set to be represented at least once. Indexed provides unique names up to equality on the real positions. The construction for a strict saving can fill a skipped position with the last row. Extra representatives are harmless for an upper bound. The smallest available capacity is the size of the distinct family.

**Boundary cases.** The standalone operation with zero rows has one empty choice and one empty hitting set. A price sheet with zero items still has the empty item selection, giving one row containing all rivals. A row with no rivals is a third case and gives zero choices. The alias between the empty test and having no tests would change the mathematics.

## Check a supplied sheet

- [Converter](certify.py) and [paired generator](crosscheck.py) accept masks for up to five rival positions and six rows. A visible price sheet can supply up to five items with a cap from 0 to 17 giving at most six full selections. Use UTF-8 TSV up to 256 KiB. Use headers Line, Invoice, the broad quote, then the rivals. Use distinct labels of at most 80 characters without outer whitespace or controls. Use aligned units and nonnegative amounts with at most nine whole digits and two decimals. Remove private fields before opening a file.
- [Lean reader](proof/Reader.lean) and [Rocq reader](proof/Reader.v) check membership, coverage, minimality and uniqueness of the list, its minimum size, each multiplicity, and the two accounting equations. Every selection producing a minimal group is assigned to exactly one list entry. The pair checks identify the actual row-by-row choices and their ID, distinctness and containment. The deterministic choice of which representative to display first is a reader convention.
- [Receipt](examples/demo/review.json) · [Example Lean](examples/demo/Invoice.lean) · [Example Rocq](examples/demo/Invoice.v) · [Recorded save](results/Save.txt). ID 29 and ID 27 demonstrate repeated choices. ID 0 and ID 12 demonstrate strict inclusion. The first strict reduction need not reach a minimal group in one step.
- [Twelve inputs](results/Agreement.txt) · [Combined Lean](examples/Invoice.lean) · [Combined Rocq](examples/Invoice.v). Both readers audited 74 declarations each. Both rejected nine alterations, including exchanged multiplicities at unchanged total, a different choice with the correct resulting group, and reversed containment.
- [Handoff tests](check_receipt.py) · [Results](results/Receipt.txt) · [Direct mode](check_cli.py) · [Results](results/CLI.txt). The 38 negative tests include edited source bytes that leave the initial masks untouched. Use a separately chosen source with the comparison command. The parser, completeness of the source, physical events and any contract stay outside the proofs.

## Look up a global or local choice

[Rust](rust/copies.rs) · [Earlier group reader](rust/groups.rs) · [Earlier numbering](rust/book.rs) · [Checks](check.py) · [Output](results/Execution.txt) · [Browser checks](results/Browser.txt)

~~~sh
rustc --edition=2021 -Dwarnings -O rust/copies.rs -o copies
./copies <<'EOF'
audit 5 19 12 22 24
reason 5 19 12 22 24
list 5 19 12 22 24
trace 5 29 19 12 22 24
copies 5 20 0 19 12 22 24
copies 5 20 1 19 12 22 24
EOF
~~~

Start with the command and number of rivals. End with one unsigned decimal mask per row. A is bit zero, B is bit one and so on. The broad quote has no bit. The order of rows matters to an ID. Names in a printed path start at 1 among rivals. IDs begin at zero and the last row changes fastest.

- **audit** reports the product, number of distinct minimal groups, repeat copies of those groups, and choices whose group can shrink. The final section also appears alone under **reason**. It gives an empty row, exactness or a fork. A fork names the two row positions, shared and alternate rival positions, two global IDs and their two resulting masks.
- **list** returns group masks paired with multiplicity. The output limit is 256 distinct groups. Larger cases still support the other commands.
- **trace** takes one global ID before the masks. **copies** takes a minimal group mask and a local ID. Group 20 on Blue is C and E. Its two local IDs 0 and 1 recover global IDs 27 and 29.
- Inputs use canonical unsigned decimal, up to 17 rival positions, 320 rows, 512 ID digits and 4096 ASCII bytes. The Rust reader uses exact multiword arithmetic. It tests the subsets of the rival positions without expanding every ordered tuple. Its largest tested product, 17^320, has 394 decimal digits.

A prior test expected both programs to sort sets by mask. The older one uses length and then the ordered sequence of positions. The corrected comparison verifies both conventions separately and checks 510 unchanged disjoint-book IDs. Two Rust builds matched a literal sweep of 74,963 tables and 1,105,369 selections. The browser test independently covered 689 tables. These are finite implementation checks.

## Local replay

Open index.html directly. For the full replay use Python 3.11+, Lean 4.37.0-rc1 with leanexport, leanchecker and lean4lean, Rocq 9.3.1 with its standard library and rocqchk, and rustc 1.99.1. No third-party Rust crates are required.

~~~sh
python3 -B verify.py --only contract
python3 -B verify.py --dual --mutate
python3 -B check.py
python3 -B crosscheck.py
~~~

The second command checks assumptions and tries altered claims and definitions in temporary copies. Both Lean readers receive one export. Rocq checks its separate proof terms. Shared bodies and finite agreement tests can expose translation mistakes. Reading the two primitive dictionaries and deciding whether they model your question remain human jobs.

Also run `python3 -B check_receipt.py` and `python3 -B check_cli.py`. The [walkthrough](README.md) gives the Blue replay.

## Unresolved

Two rules can contain the same number of names. Does dropping either one admit the same number of bad orders? How many good orders does deleting just one name exclude instead?
