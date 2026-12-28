# One Stamp for Every Book · FivePrices

[Paired studies](../../../README.md) · [Statement file](common/FivePrices.terms) · [Vocabulary](common/Vocabulary.txt) · [Lean](lean/FivePrices.lean) · [Rocq](rocq/FivePrices.v) · [Proof log](proofs.txt)

## What this pair covers

**[#026 · One Stamp for Every Book](../../../../../peachedex/guide/026.md)** · Paired selection

Detection alone needs 3 marks. One prechosen rule with a one-loss and a two-loss witness for every survivor needs 5. A single fixed witness mark is impossible.

## Replay

From the root of the repository, use Python 3.11 or later. The first command checks this kit’s imported files and compares the statements. The second requires the proof tools in the [replay guide](../../README.md).

~~~sh
python3 -B examples/pairs/first/restore.py five-marks
python3 -B examples/pairs/first/restore.py five-marks --prove
~~~

A [map of imported files](imports.json) gives each original name, its source in this edition and the expected SHA-256. The temporary copy keeps the names expected by the verifier. The proof log records an earlier run. Inspect the two primitive vocabularies before carrying a result into a different model.

Christopher D. Pang chose the question and commissioned the comparison. Hearthline in Room B prepared the companion. Follow the numbered entry for the original study and credit.
