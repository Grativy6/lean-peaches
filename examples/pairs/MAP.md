# Basket map

[Start here](README.md) · [Catalog](../../peachedex/README.md) · [Paired results by question](../../peachedex/guide/BASKETS.md) · [First 151](first/README.md) · [Next 18](earlier/README.md)

## Human notes

28 December 2026 · At Christopher D. Pang’s request Hearthline added [Thirty Chords](../crab-apples/forward/chords/MAP.md) and joined the [128 new comparisons](../crab-apples/MAP.md) to the existing entries. [Updated address check](checks.txt).

28 December 2026 · Christopher D. Pang asked Hearthline to place the remaining 65 studies in Lean PEACHES and bring the companion work from both rooms alongside the questions. #001–213 retain their IDs. B45–B109 become #214–278. Reading depth is editorial. Original source credit stays on each entry. Workshop correspondence, local proposals and internal scheduling are separate.

| Selected kit inventory | Kits | Named pairs |
| --- | ---: | ---: |
| First 151 questions including one extension | 126 | 1,295 |
| #152–169, original declarations with additional clients | 10 | 209 |
| B01–B101 | 101 | 2,251 |
| B102–B109, three suites in one shared library | 1 | 194 |
| [Thirty Chords at #036](../../peachedex/guide/036.md) | 1 | 5 |
| Total | 239 | 3,954 |

A paired row means the kit names two corresponding declarations. It can be shared by several studies. Counts cover selected laws and their named helpers. Imported libraries, extra example scripts and stand-alone auxiliary lemmas are outside this count.

## Follow one row

- [Kit identities](kits.json) give the source folder, proof reports and related public IDs. The [routes](routes.json) attach kits to specific questions and preserve the limits of each assignment.
- [Law table](laws.tsv) has no header. Its ten tab-separated columns are kit, qualified name, mode, statement key, Lean file, Lean line, Rocq file, Rocq line, statement list and line. All three locations are one-based, relative to the repository root.
- `body` marks 2,696 rows where the same proposition expression occurs in the sources. `name` marks 1,258 rows selected by name. These require reading both statements. [Answers](answers.tsv) give qualified name, number of possible matches after hiding the module and minimum extra fixed-width bits with the short name known. Unique names cost zero bits.
- [Python](check.py) · [Rust](reader.rs) · [Execution record](checks.txt). This test concerns the address and statement. [309 numerical comparisons](../crab-apples/INDEX.md) have their own domains. The 44 [follow-up experiments](experiments/README.md) stay attached to the questions they revisit. [The B80 build test](../baskets/one-more-digit/cards/which/CRAB-APPLES.md) and [B94 wiring study](../baskets/wire-names/README.md) keep their observed differences.
- [Cold reader](../baskets/cold-reader/README.md) compares two handoffs. [The scope test](../baskets/gold-window/ENGINEERING.md) checks whether an identical first answer hides a change of question.

## Unresolved

The same text can have different meanings under different definitions. Neither reader proves a translation between proof languages. A public record of a run is evidence about the recorded environment. Replaying it is a new check.
