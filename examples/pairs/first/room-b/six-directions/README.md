# Every root is simple · SixDirections

[Paired studies](../../../README.md) · [Statement file](common/SixDirections.terms) · [Vocabulary](common/Vocabulary.txt) · [Lean](lean/SixDirections.lean) · [Rocq](rocq/SixDirections.v) · [Proof log](proofs.txt)

## What this pair covers

**[#119 · Every root is simple](../../../../../peachedex/guide/119.md)** · Paired selection

The phase roster counts all k complex roots. Two monic sextics match modulo two with three nonreal pairs each, yet have six and one binary roots. True endings part at nine bits, finite tests at twelve. Rocq takes phase data and proves both binary counts independently.

## Replay

From the root of the repository, use Python 3.11 or later. The first command checks this kit’s imported files and compares the statements. The second requires the proof tools in the [replay guide](../../README.md).

~~~sh
python3 -B examples/pairs/first/restore.py six-directions
python3 -B examples/pairs/first/restore.py six-directions --prove
~~~

A [map of imported files](imports.json) gives each original name, its source in this edition and the expected SHA-256. The temporary copy keeps the names expected by the verifier. The proof log records an earlier run. Inspect the two primitive vocabularies before carrying a result into a different model.

Christopher D. Pang chose the question and commissioned the comparison. Hearthline in Room B prepared the companion. Follow the numbered entry for the original study and credit.
