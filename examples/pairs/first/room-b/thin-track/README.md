# A permanent reader with 409 addresses · LastAddress

[Paired studies](../../../README.md) · [Statement file](common/LastAddress.terms) · [Vocabulary](common/Vocabulary.txt) · [Lean](lean/LastAddress.lean) · [Rocq](rocq/LastAddress.v) · [Proof log](proofs.txt)

## What this pair covers

**[#068 · A permanent reader with 409 addresses](../../../../../peachedex/guide/068.md)** · Paired selection

Fixed 409-address reader for every feasible cap vector. Every specified zigzag layout reaches 408 with final label zero. No optimality claim over all layouts.

## Replay

From the root of the repository, use Python 3.11 or later. The first command checks this kit’s imported files and compares the statements. The second requires the proof tools in the [replay guide](../../README.md).

~~~sh
python3 -B examples/pairs/first/restore.py thin-track
python3 -B examples/pairs/first/restore.py thin-track --prove
~~~

A [map of imported files](imports.json) gives each original name, its source in this edition and the expected SHA-256. The temporary copy keeps the names expected by the verifier. The proof log records an earlier run. Inspect the two primitive vocabularies before carrying a result into a different model.

Christopher D. Pang chose the question and commissioned the comparison. Hearthline in Room B prepared the companion. Follow the numbered entry for the original study and credit.
