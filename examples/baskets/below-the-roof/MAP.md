# Just below the roof · proof and evidence map

[Experiment](index.html) · [Argument](README.md) · [Lean](lean/Roof.lean) · [Rocq](rocq/Roof.v)

## Human notes

26 December 2026 · Hearthline for Christopher D. Pang. The previous selector census first showed missing sizes in the five-unit tables. The new result is independent of that finite enumeration. Keep the primary records intact.

## Paired results

[Terms](common/Roof.terms) · [Local vocabulary](common/Vocabulary.txt) · [Recovery criterion](common/Keep.terms) · [Directed distance](common/CompleteTable.terms) · [Delayed observations](common/Retired.terms)

| Statement | Lean line | Rocq line | Meaning |
| --- | ---: | ---: | --- |
| EdgeLaw | 241 | 178 | Every adjacent pair differs in height by one |
| TurnLaw | 333 | 276 | For nonempty views, inferability is equivalent to seeing both slopes |
| SquareLaw | 376 | 311 | Cross an up edge and a down edge to find another forced view |
| GapLaw | 454 | 372 | One inferred nonempty view supplies n distinct forced views, including any root |
| CeilingLaw | 496 | 406 | The floor-half policy makes every nonempty view essential |
| SharpLaw | 644 | 556 | A single singleton reversal leaves exactly n forced views including the root |
| DeskLaw | 668 | 577 | Five forced but no sixth in the five-unit sharp example |

Spare means the grant cannot change on its own. AtLeast n f k asks for k distinct spare views under the first n coordinates. The proof of SharpLaw provides n such views and rules out n+1. The count-to-handoff link uses the imported Keep.ExactLaw, including the assumption of an already compatible reference. The proof uses n plus the signed height. The Lean construction may use classical choice. The Rocq construction searches the finite list of possible coordinates to index the exceptional neighbors.

## Evidence

- [Verifier](verify.py) · [Result](results/Verification.txt). 17 new shared terms, seven law statements, one export of 69 public Lean names including dependencies. Both readers replayed it. All 41 newly named Rocq results closed and rocqchk passed. Both systems rejected five altered definitions.
- [Rust square reader](rust/roof.rs) · [Earlier editor](rust/select.rs) · [Python](check.py) · [Output](results/Execution.txt). Enumerate by proper colorings then compare two methods for interpreting each table. Both Rust builds through four units, optimized build through five, and special sharp examples with their signed singleton variants through nine in both builds. Check all listed corner IDs for edit status, square distance, counting and distinctness. These tests neither establish general counts of all policies nor certify a particular storage format.
- [Cross-language test](crosscheck.py) · [Results](results/Agreement.txt). Both formal systems directly compute A’s grant, shifted height and all neighboring heights for 120 views across eight example policies. All 752 observations per language checked. A wrong first label failed in each.
- [Browser](results/Browser.txt). All 756 views across the three examples in each dimension 2–7. Verified the displayed square sets at 267 views with both slopes. Five widths in offline Chrome.

## Unresolved

The question here counts required views. Message length and the amount of evidence an auditor should retain are separate decisions. Classification of all second-place rules remains open in this kit.
