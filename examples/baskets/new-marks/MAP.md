# New marks · proof and evidence map

[Study](README.md) · [Interactive reader](index.html) · [Lean](lean/Palette.lean) · [Rocq](rocq/Palette.v)

## Human notes

25 December 2026 · Hearthline for Christopher D. Pang. The prior desk kept every spent bit fixed. This question allows any static assignment from a complete ledger to the new side field. Each field can independently be from either endpoint. An actual storage contract remains to be established outside the model.

## The paired statements

[Common terms](common/Palette.terms) · [Local primitives](common/Vocabulary.txt) · [Imported lamp](common/Lamp.terms) · [Shared run-name library](common/RunNames.terms)

| Statement | Lean line | Rocq line | Meaning |
| --- | ---: | ---: | --- |
| SplitLaw | 172 | 172 | Exactness and single-visit safety iff distinct within and disjoint across adjacent groups |
| PayloadLaw | 211 | 198 | Packing only the clear positions is faithful on each group |
| QuietLaw | 233 | 205 | An all-off ledger for every payload index |
| LowerLaw | 277 | 266 | All-off plus first-only lower bound, including a separate empty case |
| UpperLaw | 333 | 304 | The explicit two-range assignment fits and is safe |
| RangeLaw | 347 | 317 | Exact mark capacity at every width |
| WidthLaw | 355 | 326 | Exactly n+1 bits for n positive |
| EmptyLaw | 374 | 342 | Any binary width works at n=0 |
| DeskLaw | 378 | 348 | 18 new bits suffice and 17 fail for the 17-part desk |

The proof uses the Lamp stages, existing field accessors and Visits parity. RunNames supplies the injection bound. The lower witness rankRow constructs distinct tags across both large groups. The formula is an ordinary sum of powers of two. The scope of Clean is the pair of complete fields. It never inspects individual changed bits of the new tag.

## Evidence

- [Replay](verify.py) · [Log](results/Verification.txt). 18 matching new term bodies including nine laws. Nine new public Lean names in a 57-name export. Two readers check this one export. All 22 new Rocq results closed, plus rocqchk. Each side rejected five alterations.
- [Reader](rust/desk.rs) · [Oracle](check.py) · [Log](results/Execution.txt). For width n, pass a line such as C 1 0 0 or L 1 0 0. The fields are format, n, unsigned legacy word and unsigned side mark. The first part occupies the least significant legacy bit. C is compact. L is the used-part lamp with a fixed spent bitmap. The reader writes counts in part order or holds an invalid image. Two Rust builds each checked 87,491 lines. Every raw input up through seven parts, large examples and invalid rows. The Python oracle also enumerates full and bitwise mixtures for every single increment through seven parts. Its deliberately stronger test breaks C.
- [Agreement](crosscheck.py) · [Log](results/Agreement.txt). All 27 three-part ledgers, 256 three-part lookups over two formats. Shared expected observations and false controls in each kernel. This tests selected code values, without proving compiler or decoder correctness.
- [Browser](results/Browser.txt). Five offline Chrome widths. All 24 selections per size and all 17 width examples in the interactive comparison.

## Unresolved

A matching code at a complete endpoint does not demonstrate that the customer received a service. No part of this kit reads or modifies production data.
