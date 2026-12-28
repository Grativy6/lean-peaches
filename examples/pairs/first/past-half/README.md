# After halfway · PastHalf

[Paired studies](../../README.md) · [Statement file](common/PastHalf.terms) · [Vocabulary](common/Vocabulary.txt) · [Lean](lean/PastHalf.lean) · [Rocq](rocq/PastHalf.v) · [Proof log](proofs.txt)

## What this pair covers

**[#081 · After halfway](../../../../peachedex/guide/081.md)** · Paired selection

At k ≥ 2 the only hit is 2k+1 whenever 18n ≤ 55k+248 or 14n+20 ≤ 43k. The first intercept is optimal. For the 495,632 later positions in the finite part, thirty low bits suffice to see two 1s and 29 fail at (k,n)=(503,1239). Includes the original bound at k=1.

## Replay

From the root of the repository, use Python 3.11 or later. The first command checks this kit’s imported files and compares the statements. The second requires the proof tools in the [replay guide](../README.md).

~~~sh
python3 -B examples/pairs/first/restore.py past-half
python3 -B examples/pairs/first/restore.py past-half --prove
~~~

A [map of imported files](imports.json) gives each original name, its source in this edition and the expected SHA-256. The temporary copy keeps the names expected by the verifier. The proof log records an earlier run. Inspect the two primitive vocabularies before carrying a result into a different model.

Christopher D. Pang chose the question and commissioned the comparison. Hearthline in Room A prepared the companion. Follow the numbered entry for the original study and credit.

[Source notice · LICENSE](LICENSE)
