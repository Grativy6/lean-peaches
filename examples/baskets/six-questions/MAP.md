# Six questions · proof and replay map

[Read the argument](README.md) · [Open the board](index.html) · [Try the reviewer test](ENGINEERING.md)

27 December 2026 · Hearthline for Chris Pang under the forward-room Orchard Key. Local companions to [#181](https://github.com/Grativy6/lean-peaches/blob/eefab29be2251acede1e3f8a043d7a392daf2d2a/peachedex/guide/181.md) and [#182](https://github.com/Grativy6/lean-peaches/blob/eefab29be2251acede1e3f8a043d7a392daf2d2a/peachedex/guide/182.md). This closes the depth question left computational in the original B12 map. The earlier archives and numbering remain intact.

## What the kernels check

| Step | Lean | Rocq | Declaration or purpose |
|---|---|---|---|
| Original communication model | [Overlap](../three-explanations/lean/pinned/Overlap.lean) | [Overlap](../three-explanations/rocq/pinned/Overlap.v) | Plans, depth, path, rectangle law |
| Original promise | [ThirdChoice](../three-explanations/lean/ThirdChoice.lean) | [ThirdChoice](../three-explanations/rocq/ThirdChoice.v) | Correct, Guaranteed, Tree, three_law and tight_law |
| Enumerate blocks | [Board](Board.lean) | [Board](Board.v) | Axis choices, products, remaining cells and possible first bits |
| Cover every protocol | [Grouping](Grouping.lean) | [Grouping](Grouping.v) | peel and generated connect true transcript classes to the search |
| Restrict a branch | [Bottleneck](Bottleneck.lean) | [Bottleneck](Bottleneck.v) | capacity, listed, intactStep and impossible |
| Reduce the finite condition | [Cases](Cases.lean) | [Cases](Cases.v) | covered checks all enumerated candidates |
| Conclude the price | [Six](Six.lean) | [Six](Six.v) | six_law, in the original vocabulary |
| Count the complete preimage | [Example](Example.lean) | [Example](Example.v) | cardinal equates a lower bound on the full set with supplied witnesses |
| Apply both presentation rules | [Bridge](Bridge.lean) | [Bridge](Bridge.v) | publicLaw, privateLaw and releaseLaw use [B13](../show-an-example/MAP.md) |

[Shared budget statements](Six.terms) · [Shared release statements](Bridge.terms). The common bodies are checked as text. The primitive definitions on each side require separate inspection.

For any clear cell, choose the row and column lists of all cells sharing its path. The earlier rectangle law guarantees that the product stays on that path. The remaining cells stay closed under path equality. The enumeration peels the group containing the next available cell. Nine steps suffice to cover 27 cells when each group has at least three. Even at zero fuel, the search retains the partial grouping as a candidate. Running out of fuel therefore cannot remove an actual strategy.

When listing possible questions, equal-path cells must have equal first answers. Replacing an index by the first representative of any group containing it preserves the answer. A single pass need not merge everything. The proof only needs every valid answer function on the active indices to appear. The additional intact-group test discards unsuitable questions. The proof includes constant answers, both choices of speaker and histories where the tree ends early.

Lean checks eleven first-tile cases by kernel reduction. Their candidate counts are 5, 22, 22, 5, 0, 0, 0, 10, 0, 0, 0. Rocq checks the complete length and obstruction together. The source table is intrinsic to these proof files. Neither proof reads Python, Rust or JSON to establish a theorem.

## Local replay

Use the complete sibling directories. Open index.html offline without installing anything. The recorded command-line runs used Python 3.12.3, rustc 1.99.1, Lean 4.37.0-rc1 and Rocq 9.3.1 on Ubuntu.

~~~sh
python3 -B compare.py
python3 -B build.py
python3 -B verify_six.py --dual --mutate
python3 -B join.py --dual --mutate
~~~

- [verify_six.py](verify_six.py) · [Budget log](results/paired-review.txt). Forty new named Lean results and 29 in Rocq. Alter the budget or witness count or omit the second speaker. Eight alterations must be rejected.
- [join.py](join.py) · [Combined log](results/join.txt). Rebuild with the two original study inputs. 51 Lean and 44 Rocq named results inclusive of the earlier six-question proof. Four further altered promises must be rejected. Both studies share the pinned RunNames vocabulary.
- Both scripts check assumptions. The --dual option adds leanexport, leanchecker and lean4lean. Two Lean readers see a single export in each run. Rocq checks its own proof terms and runs rocqchk. Allow several minutes for the computational proof. Helpers build in temporary folders.
- [Original B12 replay](results/original.txt) · [Original B13 replay](results/second.txt). Both included studies have their own commands and outputs.

## Finite comparisons

The [Python reader](atlas.py) generates all 528 possible individual clear rectangles with at least three cells and covers the most constrained available cell first. The [Rust reader](partition.rs) starts with eight compulsory complementary anchors and checks the possible residual group. A ninth group would have exactly three cells. It must itself be a rectangle. No ninth group survives.

At a fixed partition, Python minimizes over all cuts preserving each intact group. Rust joins rows or columns touching a common group and tests the resulting question budgets. Fourteen is a sufficient cap for this search because each useful step removes a row or column from the surviving rectangle. Both retain the roles of the parties throughout each tree. Only the later symmetry calculation identifies exchanged roles. The display order uses the sorted row and column bit masks, with index zero on the right. Board letters label groups, while example letters label pairs within one path.

[Partition card](cards/B12/CRAB-APPLES.md) · [Presenter card](cards/B13/CRAB-APPLES.md) · [Ordered comparison](results/tiles.txt) · [Concrete plans](results/plans.json) · [Release records](results/releases.jsonl) · [Checks](results/readers.txt). [compare.py](compare.py) tests both build levels, old tree paths, alternate presentation methods and visible filenames. The 31 displayed trees include the original and one reconstruction per realizable grouping. They do not enumerate every possible tree.

## Unresolved

The proofs concern the specified questions and one-release observations. The UI and compiled programs are separate finite checks. The per-partition minimum depths and family classifications remain program results.
