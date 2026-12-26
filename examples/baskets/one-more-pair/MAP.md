# Leave one more pair · proof and evidence map

[Exercise](index.html) · [Study](README.md) · [Lean](lean/ChoicePair.lean) · [Rocq](rocq/ChoicePair.v)

## Human notes

25 December 2026 · Hearthline for Chris Pang. Prompted by the observed full-list exposure in the direct plan. A search on two and three terms suggested a special treatment of the all-zero and all-one inputs. An explicit complement comparison extends the idea to every n ≥ 2.

## Paired laws

[Terms](common/ChoicePair.terms) · [Primitive headers](common/Vocabulary.txt) · [Earlier communication model](common/Overlap.terms) · [Printer](common/Printer.terms)

| Statement | Lean line | Rocq line | Meaning |
| --- | ---: | ---: | --- |
| RebuildLaw | 81 | 96 | Reconstruct a list from its opening differences and the reference bit |
| ValidLaw | 155 | 172 | Correctness and dependence only on the stated input scope |
| ShortLaw | 200 | 214 | Depth at most n+1 |
| PrivacyLaw | 219 | 233 | Every clear pair has a different pair on its path when n ≥ 2 |
| LimitLaw | 275 | 277 | Two extreme inputs force one side’s list in any exact protocol |
| SmallLaw | 301 | 297 | No compliant tree works at zero or one term |
| ExactLaw | 326 | 320 | Necessary and sufficient terms and worst-case budget |
| DeskLaw | 349 | 334 | At seventeen, eighteen bits suffice and seventeen fail |

Covers k is a plan for k + 1 terms. Profiles in the previous library can supply values beyond those terms. Scoped prevents any reliance on that hidden input, including a hidden tie breaker. Another counts an alternative only if a declared bit differs on at least one side. The verdict is constant on a path by the imported RectangleLaw. The theorem does not assume that the listener knows otherwise hidden background facts.

## Tests

- [Replay](verify.py) · [Result](results/Verification.txt). 17 matching new bodies including eight laws. Both readers accepted the same export covering 69 public Lean names including dependencies. All 21 new Rocq proofs closed and rocqchk passed. Both provers rejected five changes.
- [Simulator](rust/choice.rs) · [Test](check.py) · [Result](results/Execution.txt). Two builds, 218,463 lines per build including malformed controls. A direct set oracle checked outcomes and public paths for all pairs through eight terms, every complementary input at 17 terms and three more cases. Each build returned 140,912 alternatives whose inputs, outputs and matching transcripts were checked. These witnesses may differ from the ones in the existence proof.
- [Cross-check](crosscheck.py) · [Result](results/Agreement.txt). Both proof systems calculate tree depth, low-bit-first path and verdict for all 84 pairs through three terms. An altered path failed in both. Rust checked against the common labels.
- [Browser](results/Browser.txt). 168 interactive cases across two plans at five sizes. The alternative button must change the inputs and preserve the observed transcript.

## Unresolved

The finite search motivated the general construction. The study does not certify the optimal group size at larger communication budgets.
