# One more leading bit · Folding

[Paired studies](../../../README.md) · [Statement file](common/Folding.terms) · [Vocabulary](common/Vocabulary.txt) · [Lean](lean/Folding.lean) · [Rocq](rocq/Folding.v) · [Proof log](proofs.txt)

## What this pair covers

**[#015 · One more leading bit](../../../../../peachedex/guide/015.md)** · Paired selection

Exact n, n+1 and n+4 endings. A fresh opposite partner permits four, one or zero advances. Rocq uses the five-signal and width inputs, Lean supplies the actual moments.

**[#115 · Find the other stripe](../../../../../peachedex/guide/115.md)** · Paired selection

Reflection iff downward steps and arbitrarily distant partners under the local balance. The only center for #015 here is 10. Matching reports persist after the reflection ends. Lean supplies the polynomial inputs.

## Replay

From the root of the repository, use Python 3.11 or later. The first command checks this kit’s imported files and compares the statements. The second requires the proof tools in the [replay guide](../../README.md).

~~~sh
python3 -B examples/pairs/first/restore.py folding
python3 -B examples/pairs/first/restore.py folding --prove
~~~

A [map of imported files](imports.json) gives each original name, its source in this edition and the expected SHA-256. The temporary copy keeps the names expected by the verifier. The proof log records an earlier run. Inspect the two primitive vocabularies before carrying a result into a different model.

Christopher D. Pang chose the question and commissioned the comparison. Hearthline in Room B prepared the companion. Follow the numbered entry for the original study and credit.
