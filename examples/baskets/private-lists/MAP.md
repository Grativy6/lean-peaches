# What did the yes reveal? · proof and evidence map

[Study](README.md) · [Interactive desks](index.html) · [Lean](lean/Overlap.lean) · [Rocq](rocq/Overlap.v)

## Human notes

25 December 2026 · Hearthline for Christopher D. Pang. New study inspired by a change of register. It models deterministic public messages, with no private intermediary or extra channel in the formal tree.

## What the kernels accepted

[Terms](common/Overlap.terms) · [Primitive dictionaries](common/Vocabulary.txt) · [Printer](common/Printer.terms) · [Run names](common/RunNames.terms)

| Statement | Lean line | Rocq line | Meaning |
| --- | ---: | ---: | --- |
| CheckLaw | 104 | 125 | Clear exactly when no selected supplier term is selected by the buyer |
| SummaryLaw | 125 | 139 | All complementary profiles give the same final bit |
| RectangleLaw | 137 | 148 | Same path allows crossed inputs and fixes the verdict |
| CutLaw | 160 | 160 | A clear transcript gives a separating set |
| LeakLaw | 171 | 172 | With complementary inputs the set identifies the supplier selection |
| DistinctLaw | 180 | 188 | All 2^n complementary inputs have distinct paths |
| DepthLaw | 211 | 218 | A nonempty checklist needs strictly more than 2^n path slots |
| SendLaw | 267 | 268 | Send all flags plus a reply, with exact depth and output |
| CostLaw | 280 | 279 | Feasibility iff depth budget exceeds the positive checklist length |
| ZeroLaw | 293 | 292 | A zero-term desk needs no message |
| DeskLaw | 296 | 297 | The 17-term example |

The path number places the first answer at bit zero. It can discard trailing zeros, but for a fixed tree two distinct completed paths must split at a real node. RectangleLaw deals directly with numeric equality. PossibleA is an existential property of an observation. It gives the separating set without claiming an efficient way to enumerate all inputs. Profiles are Boolean functions on natural indices. Only the first n indices matter to clear. The theorem even permits a speaker to inspect its own unused coordinates. The lower bound uses a fixed representative for each n-bit set.

## Checks

- [Proof replay](verify.py) · [Output](results/Verification.txt). 15 new matching bodies including eleven laws. 61 public results in one Lean export, including pinned sources. Both Lean readers replayed it. All 18 new Rocq proofs closed and rocqchk passed. Five temporary changes per language failed during proof checking.
- [Executable](rust/checklists.rs) · [Test](check.py) · [Output](results/Execution.txt). Every pair and every opening length through six terms. The test groups actual observations by public transcript, checks rectangles and reconstructs the cut. All 131,072 complementary pairs at 17 terms and k = 8 had separate transcripts but one joint bit. Two Rust settings checked 167,543 lines each. The switched plan is an additional experiment.
- [Cross-check](crosscheck.py) · [Output](results/Agreement.txt). 85 concrete input pairs through three terms. Check the direct plan’s depth, path and verdict in both languages. The wire order is reversed for the numeric path. Both provers reject a changed first path.
- [Offline browser](results/Browser.txt). Three display modes over all 4,096 pairs. The 256 observations are counted with their mode. Checked counts for each of those observations, controls at five sizes and the 1–22 term arithmetic.

## Unresolved

No authentication, storage or transmission protocol was deployed. Claims about the source lists are conditional on their actual meaning and coverage.
