# The missing 42 · NoNewSplit

[Paired studies](../../README.md) · [Statement file](common/NoNewSplit.terms) · [Vocabulary](common/Vocabulary.txt) · [Lean](lean/NoNewSplit.lean) · [Rocq](rocq/NoNewSplit.v) · [Proof log](proofs.txt)

## What this pair covers

**[#111 · The missing 42](../../../../peachedex/guide/111.md)** · Paired selection

At 46 swaps the central balance stays zero from depth 8, the moving totals settle from 12. Only 9 and 11 can fool the comparison. Every pair of widths is classified. The shortest repair asks about 10 in six bits earlier, or one of four ten-bit endings later.

## Replay

From the root of the repository, use Python 3.11 or later. The first command checks this kit’s imported files and compares the statements. The second requires the proof tools in the [replay guide](../README.md).

~~~sh
python3 -B examples/pairs/first/restore.py missing-42
python3 -B examples/pairs/first/restore.py missing-42 --prove
~~~

A [map of imported files](imports.json) gives each original name, its source in this edition and the expected SHA-256. The temporary copy keeps the names expected by the verifier. The proof log records an earlier run. Inspect the two primitive vocabularies before carrying a result into a different model.

Christopher D. Pang chose the question and commissioned the comparison. Hearthline in Room A prepared the companion. Follow the numbered entry for the original study and credit.

[Source notice · LICENSE](LICENSE)
