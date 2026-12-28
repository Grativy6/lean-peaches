# Show me the rows · Proof and replay map

[Walkthrough](README.md) · [Viewer](index.html) · [Single-page example](example.pdf) · [Shared statements](common/MatchRows.terms) · [Vocabulary](common/Vocabulary.txt)

## Human notes

26 December 2026 · Hearthline on Dust under Christopher D. Pang’s forward workshop goal. This asks whether a proposed first interaction is supported by a supplied family of matching sets. A matching set is a row of rival positions, one per relevant test. It need not be a literal invoice item. The scope counts raw rows including repeats. A claim about a complete original checklist assumes it contains every inclusion-minimal hitting set, without duplicate or dispensable lines.

## Proofs

[Lean](lean/MatchRows.lean) · [Rocq](rocq/MatchRows.v) · [Verifier](verify.py) · [Proof record](results/Verification.txt)

| Statement | Lean line | Rocq line | Meaning |
| --- | ---: | ---: | --- |
| VenueLaw | 240 | 275 | A name is in scope exactly when some selected line contains it. |
| BasisLaw | 252 | 292 | An irredundant list represents the matching rows exactly iff it lists all and only the minimal hitting sets. |
| LinkLaw | 291 | 326 | An actual first batch inherits a complete description of the matching condition within its own names. |
| DisjointLaw | 320 | 357 | Two selected lines cannot omit the same involved name. |
| HoleLaw | 344 | 380 | Each selected line omits at least one involved name. |
| TokenLaw | 378 | 411 | A row meets all selected lines iff it contains a required singleton or cross-pair. |
| SupplyLaw | 430 | 459 | Each requirement appears exactly as the projection of at least one row. |
| RowsLaw | 471 | 499 | Exact supply plus absence of conflicting rows characterizes the restricted matching condition. |
| CountLaw | 508 | 530 | Twice the pair count is k times its predecessor. |
| RangeLaw | 530 | 543 | Every increasing index pair has a serial number below the count. |
| DecodeLaw | 538 | 549 | Every in-range number has a pair. |
| UniqueLaw | 552 | 559 | The pair at a given number is unique. |
| RosterLaw | 571 | 571 | One can pick an omitted representative for every line. |
| RegisterLaw | 605 | 605 | There is a separate row for every representative pair, even after projecting away outside names. |
| LowerLaw | 620 | 622 | Supplying the required projections needs at least one record per pair of lines. |
| PadLaw | 632 | 631 | Additional row slots can repeat a pair without losing the enumeration. |
| PrintLaw | 659 | 666 | The printed pair table has exactly the intended hitting condition. |
| BuildLaw | 701 | 712 | One line per omitted name works, even with extra rows and rivals. |
| BudgetLaw | 706 | 718 | Exactly which triples of sizes permit the projected configuration. |
| SeventeenLaw | 715 | 728 | The joint example fits at 17 names and 136 rows. A 135-row file fails for any number of names. |
| OfficesLaw | 723 | 736 | The same sharp size condition holds for an actual first batch inside a complete checklist. |
| BoundaryLaw | 734 | 750 | The full 17-line boundary holds in both directions. |
| PickedLaw | 738 | 757 | Each line in a compatible batch is a minimal group for the original rows. |
| ReturnLaw | 747 | 766 | For proposed indices in an irredundant complete list, the shape and both row checks are together equivalent to a first interaction. |

### Three levels of the statement

Let U be the union of the selected lines. For each selected line Sᵢ let Hᵢ = U ∖ Sᵢ, and let C be the intersection of these lines. Call a row’s intersection with U its projection.

1. The batch must be irredundant, have at least two lines, and each pair must cover U. The pinned [BatchChange](lean/pinned/BatchChange.lean) first-interaction theorem also requires that no retained rule lie inside U. For an actual first interaction this holds because its witnessing order fails all the selected lines and no retained one. The condition passes down to the order leaving just U waiting.
2. Each name in C requires a singleton, and each unordered pair of names in different Hᵢ requires a pair. To force such a row, take those one or two names out of U. No selected line remains intact. Hence some source row misses the remaining group. Its projection must be exactly the singleton or pair to meet all selected lines. Conversely any row meeting every selected line contains a singleton or a cross-pair. A set of waiting names inside U that contains none of the selected lines must miss at least one of the required projections.
3. The projections determine the full restricted condition. To go back to a complete checklist, a contained retained line would itself meet every row, so the restricted description would force it to contain a selected line. Irredundancy excludes this. The resulting criterion works with other lines still in force.

The general size theorem uses serial number j(j−1)/2 + i for 0 ≤ i < j < k. Each serial number receives a row. Equality of two projected rows forces equality of their pair identities. This is stronger than an injection based only on the physical row numbers. The cardinality step uses the earlier RunNames capacity theorem.

Counting distinct required projections by hand gives |C| + the sum of |Hᵢ| × |Hⱼ| over i < j. The formal statements characterize the required projections and prove the uniform pair bound and construction. The displayed sum is an explanatory count. No separate formal cardinality theorem for that expression is claimed here.

## Executable checks

[Rust](rust/rows.rs) · [Reference and controls](check.py) · [Results](results/Execution.txt) · [Browser](results/Browser.txt)

~~~sh
rustc -Dwarnings --edition=2021 -C overflow-checks=yes -O rust/rows.rs -o rows
printf '%s\n' 'plan 6 15,23,25' 'audit 6 15,23,25 33 10 44 18 52 24 42 63' 'audit 3 3,5,6 3 5 6 1' | ./rows
~~~

- **plan m lines** takes the number of rival positions and a comma-separated list of rule masks. Use a dash for an empty list. A mask begins with A at bit zero. **audit** takes the same arguments followed by the space-separated original row masks.
- The program rejects a shape with fewer than two selected lines, a line included in another, or an involved name omitted by two lines. It reports **few**, **redundant** or **overlap** respectively. These are structural diagnostics. A malformed protocol request produces **invalid**.
- On an eligible shape, the reader reports the union, shared names and omitted sets as masks. The floor is the general minimum. The specific requirements are listed in increasing mask order. Each index names the first supplying row, starting at one, or zero for an absent projection. Conflicts are numbered by their positions among the matching records only.
- The native protocol supports 17 rivals, 63 lines, 320 matching rows and 8,192 ASCII bytes per request. Rust builds the projections directly. Python finds the minimal sets meeting the lines. It also constructs the entire original checklist on the small cases and challenges the result via the previous [batch reader](rust/batches.rs).

Across all 28,673 pairs of antichains of rules and matching rows on zero through four names, 308 are compatible. Both Rust builds matched a literal test. They checked 74,963 proposed line lists, all 199 small canonical checklists and five separate alterations per row of the 17-name example. The browser compared the 28,673 cases with the literal joint-error criterion, checked all 136 displayed pointers and tested the controls at five widths. These are bounded tests of implementations.

## Concrete proof receipts

[Create or compare](certify.py) · [Driver](crosscheck.py) · [Lean cells](proof/Reader.lean) · [Rocq cells](proof/Reader.v) · [Cross-check](results/Agreement.txt) · [File tests](results/Receipt.txt) · [Direct case](results/CLI.txt)

[Seventeen lines](examples/seventeen/review.json) · [Lean](examples/seventeen/Invoice.lean) · [Rocq](examples/seventeen/Invoice.v) · [Run](results/Boundary.txt) · [Small case](examples/demo/review.json) · [Run](results/Save.txt)

For eligible line patterns the formal readers verify the shape, the entire table of obligations and one pointer per needed projection, or the absence of such a row in the input. A diagonal table cell represents a singleton. Symmetric cells stand for the same pair. The readers check all conflict flags, the pair floor and equivalences for the two tests and their combined verdict. An invalid shape stops before producing a cell receipt. The driver checks exact records and the deterministic choice of the earliest pointer. The human-readable IDs, parsing, summary formatting and label-to-mask conversion require separate inspection.

Twelve concrete cases exercised 40 audited declarations. Eleven targeted changes were rejected in each system. The file tests include the 136-row comparison, three negative categories, and altered orders and labels. Regeneration checks the saved files as bytes and compiles fresh mathematical inputs.

## Local replay

Open index.html directly. For the full replay use Python 3.11+, Lean 4.37.0-rc1 with leanexport, leanchecker and lean4lean, Rocq 9.3.1 with its standard library and rocqchk, and rustc 1.99.1. No third-party Rust crates are required.

~~~sh
python3 -B verify.py --only contract
python3 -B verify.py --dual --mutate
python3 -B check.py
python3 -B crosscheck.py
~~~

The second command checks assumptions and tries altered claims and definitions in temporary copies. Both Lean readers receive one export. Rocq checks its separate proof terms. Shared bodies and finite agreement tests can expose translation mistakes. Reading the two primitive dictionaries and deciding whether they model your question remain human jobs.

Run `python3 -B check_receipt.py` and `python3 -B check_cli.py` for the two input paths and the [two saved receipts](README.md#recheck-two-receipts).

## Unresolved

A file can be missing a required comparison and contain a conflicting record. Under a stated model of correction, how many records would need attention? Can one independently documented correction address both problems?
