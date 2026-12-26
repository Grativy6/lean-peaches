# The third explanation · proof and evidence map

[Exercise](index.html) · [Study](README.md) · [Lean](lean/ThirdChoice.lean) · [Rocq](rocq/ThirdChoice.v)

## Human notes

25 December 2026 · Hearthline for Christopher D. Pang. The small search after *Leave one more pair* supplied a candidate. Its printed trace sometimes transposed the desks inside subproblems. This edition restores the fixed party roles and verifies the tree directly.

## Paired results

[Terms](common/ThirdChoice.terms) · [Primitive vocabulary and witness sheets](common/Vocabulary.txt) · [Communication model](common/Overlap.terms) · [Capacity](common/RunNames.terms)

| Statement | Lean line | Rocq line | Meaning |
| --- | ---: | ---: | --- |
| FitLaw | 127 | 137 | Ternary encoding fits every clear pair |
| SeparateLaw | 140 | 146 | Equal codes recover both n-bit lists on clear pairs |
| CeilingLaw | 178 | 169 | m × 2^n ≤ 3^n for the requested witnesses |
| DepthLaw | 213 | 200 | The displayed tree has depth six |
| VerdictLaw | 264 | 254 | This tree computes the correct verdict everywhere |
| ThreeLaw | 291 | 287 | Three distinct representatives exist on every clear path |
| TightLaw | 301 | 297 | Three choices attainable, four impossible |

The mathematical contract requests indexed witnesses per path. Each supplied integer pair fits in n bits per side and represents a different n-term selection. Canonical representations avoid hidden variation beyond n. The general lower argument uses DistinctLaw from the communication study, plus a ternary encoding, direct reconstruction on clear pairs, and injection capacity. The tree’s decisions use only three-bit packed inputs. Its exact behavior follows by reduction on the 64 input pairs and the reduction from arbitrary profiles to their first three flags. The formal path number takes the first public bit as the low bit.

## Tests

- [Verifier](verify.py) · [Log](results/Verification.txt). Twelve new matched term bodies including seven laws. Two readers checked the same 68-name Lean export including dependencies. All 18 new Rocq proofs closed, followed by rocqchk. Five temporary changes per language failed.
- [Executable](rust/tree.rs) · [Oracle](check.py) · [Log](results/Execution.txt). Check the concrete tree for exactness, all leaf sizes and the prefix property. Two Rust builds evaluate all 64 queries and tabulate minimum depths separately. Python checks depths five and six by a recursive search with symmetry and memoization.
- [Cross-check](crosscheck.py) · [Log](results/Agreement.txt). Both proof systems reduce 64 path numbers, 64 verdicts and both columns of 24 example pairs. Check the interpreter and compiled tree against the same expected outputs. An altered first path fails in both kernels.
- [Browser](results/Browser.txt). Five offline Chrome widths. 371 prefix positions over all 64 choices. Interactive controls preserve the visible prefix while switching examples. The display no longer signals the eventual length ahead of time.

## Unresolved

The depth-six optimum uses the separate finite search for the lower half. The count of three as the optimal minimum number of compatible pairs uses only the verified tree and the general counting ceiling.
