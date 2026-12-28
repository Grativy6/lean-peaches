# The seventeenth chair · Chairs

[Paired studies](../../README.md) · [Statement file](common/Chairs.terms) · [Vocabulary](common/Vocabulary.txt) · [Lean](lean/Chairs.lean) · [Rocq](rocq/Chairs.v) · [Proof log](proofs.txt)

## What this pair covers

**[#017 · The seventeenth chair](../../../../peachedex/guide/017.md)** · Paired selection

Private capacity for one No and a named Yes. Five bits for seventeen seats. The Lean bridge uses the original gate.

## Replay

From the root of the repository, use Python 3.11 or later. The first command checks this kit’s imported files and compares the statements. The second requires the proof tools in the [replay guide](../README.md).

~~~sh
python3 -B examples/pairs/first/restore.py chairs
python3 -B examples/pairs/first/restore.py chairs --prove
~~~

A [map of imported files](imports.json) gives each original name, its source in this edition and the expected SHA-256. The temporary copy keeps the names expected by the verifier. The proof log records an earlier run. Inspect the two primitive vocabularies before carrying a result into a different model.

Christopher D. Pang chose the question and commissioned the comparison. Hearthline in Room A prepared the companion. Follow the numbered entry for the original study and credit.

[Source notice · LICENSE](LICENSE)
