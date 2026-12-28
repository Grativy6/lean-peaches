# The warning bit · LastThree

[Paired studies](../../README.md) · [Statement file](common/LastThree.terms) · [Vocabulary](common/Vocabulary.txt) · [Lean](lean/LastThree.lean) · [Rocq](rocq/LastThree.v) · [Proof log](proofs.txt)

## What this pair covers

**[#053 · The warning bit](../../../../peachedex/guide/053.md)** · Paired selection

The warning bit for every row through nine changes. Both systems prove all three large exclusions. With a known winner at limits 2 to 9, four row bits identify the limit and a shift identifies the entire pair. Three adaptive bit queries cannot always recover even the limit.

## Replay

From the root of the repository, use Python 3.11 or later. The first command checks this kit’s imported files and compares the statements. The second requires the proof tools in the [replay guide](../README.md).

~~~sh
python3 -B examples/pairs/first/restore.py last-three
python3 -B examples/pairs/first/restore.py last-three --prove
~~~

A [map of imported files](imports.json) gives each original name, its source in this edition and the expected SHA-256. The temporary copy keeps the names expected by the verifier. The proof log records an earlier run. Inspect the two primitive vocabularies before carrying a result into a different model.

Christopher D. Pang chose the question and commissioned the comparison. Hearthline in Room A prepared the companion. Follow the numbered entry for the original study and credit.

[Source notice · LICENSE](LICENSE)
