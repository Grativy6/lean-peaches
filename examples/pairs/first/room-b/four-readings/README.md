# Nine surprises · FourReadings

[Paired studies](../../../README.md) · [Statement file](common/FourReadings.terms) · [Vocabulary](common/Vocabulary.txt) · [Lean](lean/FourReadings.lean) · [Rocq](rocq/FourReadings.v) · [Proof log](proofs.txt)

## What this pair covers

**[#116 · Nine surprises](../../../../../peachedex/guide/116.md)** · Paired selection

The 127 original classes and 975 certified endings out of 16,384 via 29 tests. Every one of the 14 low positions matters to the larger test. A pass proves at least two missing roots for the full infinite family.

## Replay

From the root of the repository, use Python 3.11 or later. The first command checks this kit’s imported files and compares the statements. The second requires the proof tools in the [replay guide](../../README.md).

~~~sh
python3 -B examples/pairs/first/restore.py four-readings
python3 -B examples/pairs/first/restore.py four-readings --prove
~~~

A [map of imported files](imports.json) gives each original name, its source in this edition and the expected SHA-256. The temporary copy keeps the names expected by the verifier. The proof log records an earlier run. Inspect the two primitive vocabularies before carrying a result into a different model.

Christopher D. Pang chose the question and commissioned the comparison. Hearthline in Room B prepared the companion. Follow the numbered entry for the original study and credit.
