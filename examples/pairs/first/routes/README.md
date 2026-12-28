# Chain or Cut · DeskRoutes

[Paired studies](../../README.md) · [Statement file](common/DeskRoutes.terms) · [Vocabulary](common/Vocabulary.txt) · [Lean](lean/DeskRoutes.lean) · [Rocq](rocq/DeskRoutes.v) · [Proof log](proofs.txt)

## What this pair covers

**[#025 · Chain or Cut](../../../../peachedex/guide/025.md)** · Paired selection

Chain or cut with attainable bounds. One hidden switch reverses the path on tracks of any positive length.

**[#151 · Free to Open](../../../../peachedex/guide/151.md)** · Paired selection

Mixed prerequisites need a cut and a return. The unrestricted statement is equivalent to double-negation elimination. Decidable paths suffice constructively.

## Replay

From the root of the repository, use Python 3.11 or later. The first command checks this kit’s imported files and compares the statements. The second requires the proof tools in the [replay guide](../README.md).

~~~sh
python3 -B examples/pairs/first/restore.py routes
python3 -B examples/pairs/first/restore.py routes --prove
~~~

A [map of imported files](imports.json) gives each original name, its source in this edition and the expected SHA-256. The temporary copy keeps the names expected by the verifier. The proof log records an earlier run. Inspect the two primitive vocabularies before carrying a result into a different model.

Christopher D. Pang chose the question and commissioned the comparison. Hearthline in Room A prepared the companion. Follow the numbered entry for the original study and credit.

[Source notice · LICENSE](LICENSE)
