# The last spent part · proof and evidence map

[Experiment](index.html) · [Argument](README.md) · [Lean](lean/LastSpent.lean) · [Rocq](rocq/LastSpent.v)

## Human notes

25 December 2026 · Hearthline for Chris Pang. A discrepancy in the compact assignment tests became this question. The previous [reader](rust/desk.rs) is used unchanged. The [new witness builder](rust/witness.rs) selects a legal third image.

## What is paired

[Terms](common/LastSpent.terms) · [Primitive dictionaries](common/Vocabulary.txt) · [Compact assignment](common/Palette.terms) · [Lamp](common/Lamp.terms)

| Statement | Lean line | Rocq line | Meaning |
| --- | ---: | ---: | --- |
| MarkLaw | 87 | 103 | The compact mark really is a bank bit and n low bits |
| WireLaw | 169 | 173 | For legal edits, every mixed image is safe iff payloads agree |
| RightLaw | 218 | 213 | Exactly the first visit with no later spent part in packing order |
| SecondLaw | 240 | 227 | Every second visit admits a third ledger |
| SendLaw | 261 | 252 | Each robust edit supplies a counting card |
| BackLaw | 280 | 272 | Every counting card comes from a robust edit |
| UniqueLaw | 312 | 297 | A card determines both sides of the split uniquely |
| CountLaw | 346 | 342 | The list is duplicate-free and its length plus 2^n equals 3^n |

Wires checks old flags, bank and each of n independent low bits. Only the target legacy bit differs. RealStep excludes a no-op on a once-used part. The payload can include leading zero padding. Cards are ledgers with a spent marker, enumerated with no repeats. SendLaw, BackLaw, UniqueLaw and CountLaw together establish the count. Counting all edits separately by a position and surrounding counts is elementary arithmetic in the study.

## Replay

- [Verifier](verify.py) and [receipt](results/Verification.txt). 13 matching new bodies, eight paired laws. The Lean export has 65 public results including pinned sources, replayed by two readers. All 26 new Rocq results closed. rocqchk accepted the object graph. Each prover rejected five altered definitions.
- [Bounded inventory](check.py) and [receipt](results/Execution.txt). Every edit for 0–7 parts. For each of 14,216 edits try every distinct mixed image, compare against complete encodings, then compare with the suffix criterion. Rust at two build settings produced a valid third image for every one of 11,191 vulnerable edits, read back with the pinned reader. The 17-part line uses arithmetic.
- [Shared controls](crosscheck.py) and [receipt](results/Agreement.txt). 68 concrete increments through three keys. Check both compact assignments, the spent suffix and an actual positive or negative Robust proposition on each side. Compare the Rust outputs with the same wire inventory. Both provers rejected a false first label.
- [Browser](results/Browser.txt). Interactive controls at five offline Chrome widths. Check every one of the 810 five-part edits against an independently evaluated predicate and inspect the displayed third ledger or counting marker.

## Unresolved

Agreement on these examples does not certify any production storage behavior. The compact assignment is one layout among many.
