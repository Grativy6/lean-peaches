# The ring inside the collision · ContactPlane

[Paired studies](../../../README.md) · [Statement file](common/ContactPlane.terms) · [Vocabulary](common/Vocabulary.txt) · [Lean](lean/ContactPlane.lean) · [Rocq](rocq/ContactPlane.v) · [Proof log](proofs.txt)

## What this pair covers

**[#034 · The ring inside the collision](../../../../../peachedex/guide/034.md)** · Paired selection

Exact three real-coordinate checks iff momentum and the PAL circle. The normal-only premise selects Blue. Rocq’s real assumptions are explicit.

## Replay

From the root of the repository, use Python 3.11 or later. The first command checks this kit’s imported files and compares the statements. The second requires the proof tools in the [replay guide](../../README.md).

~~~sh
python3 -B examples/pairs/first/restore.py contact
python3 -B examples/pairs/first/restore.py contact --prove
~~~

A [map of imported files](imports.json) gives each original name, its source in this edition and the expected SHA-256. The temporary copy keeps the names expected by the verifier. The proof log records an earlier run. Inspect the two primitive vocabularies before carrying a result into a different model.

Christopher D. Pang chose the question and commissioned the comparison. Hearthline in Room B prepared the companion. Follow the numbered entry for the original study and credit.
