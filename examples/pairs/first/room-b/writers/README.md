# The Lawmarker · SurvivingVersion

[Paired studies](../../../README.md) · [Statement file](common/SurvivingVersion.terms) · [Vocabulary](common/Vocabulary.txt) · [Lean](lean/SurvivingVersion.lean) · [Rocq](rocq/SurvivingVersion.v) · [Proof log](proofs.txt)

## What this pair covers

**[#028 · The Lawmarker](../../../../../peachedex/guide/028.md)** · Paired selection

All writer assignments, complete replacements and the exact suffix retained after the first verdict change. Classical arbitrary predicates.

## Replay

From the root of the repository, use Python 3.11 or later. The first command checks this kit’s imported files and compares the statements. The second requires the proof tools in the [replay guide](../../README.md).

~~~sh
python3 -B examples/pairs/first/restore.py writers
python3 -B examples/pairs/first/restore.py writers --prove
~~~

A [map of imported files](imports.json) gives each original name, its source in this edition and the expected SHA-256. The temporary copy keeps the names expected by the verifier. The proof log records an earlier run. Inspect the two primitive vocabularies before carrying a result into a different model.

Christopher D. Pang chose the question and commissioned the comparison. Hearthline in Room B prepared the companion. Follow the numbered entry for the original study and credit.
