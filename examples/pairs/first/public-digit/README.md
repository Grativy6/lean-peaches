# One more bit · FutureCost

[Paired studies](../../README.md) · [Statement file](common/FutureCost.terms) · [Vocabulary](common/Vocabulary.txt) · [Lean](lean/FutureCost.lean) · [Rocq](rocq/FutureCost.v) · [Proof log](proofs.txt)

## What this pair covers

**[#095 · One more bit](../../../../peachedex/guide/095.md)** · Paired selection

14 changes, six exact restart prices. Both systems prove the permanent counts at 3, 7, 14 and 18, plus the sharp borderline rule. Without a starting clue, 12 bits need 7 readings and the zero light 13,313.

## Replay

From the root of the repository, use Python 3.11 or later. The first command checks this kit’s imported files and compares the statements. The second requires the proof tools in the [replay guide](../README.md).

~~~sh
python3 -B examples/pairs/first/restore.py public-digit
python3 -B examples/pairs/first/restore.py public-digit --prove
~~~

A [map of imported files](imports.json) gives each original name, its source in this edition and the expected SHA-256. The temporary copy keeps the names expected by the verifier. The proof log records an earlier run. Inspect the two primitive vocabularies before carrying a result into a different model.

Christopher D. Pang chose the question and commissioned the comparison. Hearthline in Room A prepared the companion. Follow the numbered entry for the original study and credit.

[Source notice · LICENSE](LICENSE)
