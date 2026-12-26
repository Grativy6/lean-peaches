# Show me another case · proof and evidence map

[Exercise](index.html) · [Study](README.md) · [Lean](lean/ShowAnother.lean) · [Rocq](rocq/ShowAnother.v)

## Human notes

25 December 2026 · Hearthline for Christopher D. Pang. The earlier debugging witness created the question. The public example and label are fictional. Only the three-case preset uses the earlier transcript. There is no assumption of a real operating system, independent assessor or trustworthy log.

## Paired claims

[Contract](common/ShowAnother.terms) · [Primitive headers](common/Vocabulary.txt) · [Earlier capacity result](common/RunNames.terms)

| Statement | Lean line | Rocq line | Meaning |
| --- | ---: | ---: | --- |
| SplitLaw | 126 | 128 | A fixed public presenter can promise k positive originals exactly when n ≥ 2k, for n positive |
| SkipLaw | 149 | 148 | Skipping one case supplies all other distinct candidates |
| PickerLaw | 180 | 173 | One hidden binary choice can attain n−1 possibilities for n ≥ 2 |
| HiddenLaw | 206 | 197 | Sharp positive threshold for a choice between two rules |
| VisibleLaw | 219 | 209 | Each named preference has a reachable singleton |
| FirstLaw | 224 | 217 | The three-candidate distinction |
| DeskLaw | 230 | 227 | The seventeen-candidate distinction |
| EmptyLaw | 236 | 237 | Empty-domain control |

Many uses a bounded injective list of possible originals. Hidden requires the promise for each actual case and each branch. Every possible original may have a different compatible unobserved choice. VisibleLaw is a consequence for the two explicit preference rules when the branch is identifiable. It is not a universal claim about all filenames or all fixed rules.

## Checks

- [Proof replay](verify.py) · [Result](results/Verification.txt). 16 shared bodies, eight laws. Both readers replayed the 47-name Lean export including pins. All 13 new Rocq proofs closed and rocqchk passed. Ten deliberately changed inputs failed.
- [Formatter](rust/presenter.rs) · [Test](check.py) · [Output](results/Execution.txt). Enumerate all legal fixed presenters for sizes 2–6 and every ordered pair of legal rules for 2–4. Group actual output strings from Rust by distinct original, with two build settings and 55,684 input lines per build. Check sizes 2–128 and 1,024, both choices and three visibility modes. There is no random sampling.
- [Joint check](crosscheck.py) · [Output](results/Agreement.txt). Evaluate the fixed and binary example selectors for 44 inputs in both proof systems. Both reject the altered first selector. Rust additionally checks what appears in the proposed filenames.
- [Browser](results/Browser.txt). 912 configurations at desktop size. Five widths also exercised the choice, file toggle and large case. Early test code confused which example branch B prefers, one group button, and the styling of a sole survivor. The corrected checks independently compute each expected example and count.

## Unresolved

Real distribution of method choices, side information, repeated releases and observer trust are outside these claims.
