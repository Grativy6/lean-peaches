# One digit later · Scattered

[Paired studies](../../README.md) · [Statement file](common/Scattered.terms) · [Vocabulary](common/Vocabulary.txt) · [Lean](lean/Scattered.lean) · [Rocq](rocq/Scattered.v) · [Proof log](proofs.txt)

## What this pair covers

**[#105 · One digit later](../../../../peachedex/guide/105.md)** · Paired selection

All cutoffs at 20 swaps. The seven-bit recovery target costs 7, 6 or 5 fixed probes at depths 6, 7–16 or 17 and up. The five nearest positions are 1, 10, 12, 14 and 15 above the fixed ending. Five adaptive answers always suffice and are necessary.

## Replay

From the root of the repository, use Python 3.11 or later. The first command checks this kit’s imported files and compares the statements. The second requires the proof tools in the [replay guide](../README.md).

~~~sh
python3 -B examples/pairs/first/restore.py seven-positions
python3 -B examples/pairs/first/restore.py seven-positions --prove
~~~

A [map of imported files](imports.json) gives each original name, its source in this edition and the expected SHA-256. The temporary copy keeps the names expected by the verifier. The proof log records an earlier run. Inspect the two primitive vocabularies before carrying a result into a different model.

Christopher D. Pang chose the question and commissioned the comparison. Hearthline in Room A prepared the companion. Follow the numbered entry for the original study and credit.

[Source notice · LICENSE](LICENSE)
