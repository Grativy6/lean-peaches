# Compare two trees · OneFork

[Paired studies](../../README.md) · [Statement file](common/OneFork.terms) · [Vocabulary](common/Vocabulary.txt) · [Lean](lean/OneFork.lean) · [Rocq](rocq/OneFork.v) · [Proof log](proofs.txt)

## What this pair covers

**[#117 · Compare two trees](../../../../peachedex/guide/117.md)** · Paired selection

One 47-bit parent, no local loss. Ordered child degrees recover every multiplier in the progression. Sorting merges exactly 4j+3 with 4j+4. For the first eight multipliers, the minimum additional low-bit width separating actual roots is the bit length of t.

## Replay

From the root of the repository, use Python 3.11 or later. The first command checks this kit’s imported files and compares the statements. The second requires the proof tools in the [replay guide](../README.md).

~~~sh
python3 -B examples/pairs/first/restore.py one-fork
python3 -B examples/pairs/first/restore.py one-fork --prove
~~~

A [map of imported files](imports.json) gives each original name, its source in this edition and the expected SHA-256. The temporary copy keeps the names expected by the verifier. The proof log records an earlier run. Inspect the two primitive vocabularies before carrying a result into a different model.

Christopher D. Pang chose the question and commissioned the comparison. Hearthline in Room A prepared the companion. Follow the numbered entry for the original study and credit.

[Source notice · LICENSE](LICENSE)
