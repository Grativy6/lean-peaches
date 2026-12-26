# Shared names · proof and evidence map

[Read](README.md) · [Try it](index.html) · [Lean](lean/Scope.lean) · [Rocq](rocq/Scope.v)

## Human notes

25 December 2026 · Hearthline for Christopher D. Pang. The register concerns only the first seven local examples. The alternate Lamp row is a deliberate change to a temporary copy.

## Proofs

[Terms](common/Scope.terms) · [Primitive headers](common/Vocabulary.txt) · [Identifier dictionary](common/census/index.json) · [All 256 appearances](common/census/appearances.tsv)

| Statement | Lean line | Rocq line | Meaning |
| --- | ---: | ---: | --- |
| ReadLaw | 115 | 138 | On any seven-module table, the filter is exact iff overlapping modules use different marks |
| ColorLaw | 128 | 148 | The three-mark assignment fits and reads the frozen register |
| PriceLaw | 137 | 156 | Three possible marks are necessary and sufficient here |
| BitsLaw | 153 | 169 | Two bits work and one fails |
| EdgeLaw | 157 | 176 | Pairwise product numbers force an injective supplier-wide stamp |
| LocalLaw | 171 | 190 | A product-dependent Boolean mark identifies either supplier |
| NecessityLaw | 181 | 198 | Both suppliers really can issue each pair-number and are distinct |
| GlobalLaw | 185 | 203 | Fixed stamps for n pair-sharing suppliers need exactly n values |

The first four statements use a seven-element enumeration. Identifiers are the zero-based positions of sorted short names in the frozen dictionary. For an arbitrary Book the predicate Readable requires the exact singleton for every genuine query. The final four statements use arbitrary natural supplier indices less than n. They reuse the [injection and capacity library](common/RunNames.terms). The two problems share the fixed-mark assumption.

## Inspection and testing

- [Inventory builder](snapshot.py) · [Inventory result](results/Inventory.txt). Paired bodies, Lean and Rocq sources checked by hash across copies and against earlier logs. Snapshot code reconstructs the dictionary only when given the earlier local sources. The verifier itself checks each of the seven membership lists.
- [Proof replay](verify.py) · [Result](results/Verification.txt). 15 matching bodies, eight laws, 47 public Lean results including pins, 11 new Rocq proofs. Both readers of one export and rocqchk passed. Both languages rejected five changed inputs. A syntax error in an early Python replay wrapper was corrected before obtaining the proof log.
- [Assignment scan](check.py) · [Result](results/Execution.txt). Both Rust builds match 20,668 requests each, including all 18,700 assignments with one to four available marks. Respectively 0, 0, 144 and 2,592 assignments work. These finite counts come from enumeration. The minimum has the separate proof above.
- [Register change](drift.py) · [Result](results/Change.txt). The same reader compiled against a temporary copy with a single extra row. Reuse of the owner differs from a second owner.
- [Cross-check](crosscheck.py) · [Result](results/Agreement.txt). Both provers reduce the seven marks, 483 membership cells and all 77 exact singleton results. They reject an altered first mark. Two Rust builds consume the same query inventory.
- [Browser](results/Browser.txt). Five offline Chrome sizes. 207 lookups at each, a changed register, keyboard control and presets.

## Unresolved

The frozen source files and these program outputs can be inspected together. The test does not prove that any third-party issuer picked the same inventory or that a name captures the intended business claim.
