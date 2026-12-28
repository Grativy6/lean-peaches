# Four missing places · FiftyFive

[Paired studies](../../../README.md) · [Statement file](common/FiftyFive.terms) · [Vocabulary](common/Vocabulary.txt) · [Lean](lean/FiftyFive.lean) · [Rocq](rocq/FiftyFive.v) · [Proof log](proofs.txt)

## What this pair covers

**[#120 · Four missing places](../../../../../peachedex/guide/120.md)** · Paired selection

Exactly 1,082,027,908,414,794 distinct roots. The least common width separating them is 55 bits. Exactly six 54-bit endings split into two occupied 55-bit words.

## Replay

From the root of the repository, use Python 3.11 or later. The first command checks this kit’s imported files and compares the statements. The second requires the proof tools in the [replay guide](../../README.md).

~~~sh
python3 -B examples/pairs/first/restore.py quadrillion
python3 -B examples/pairs/first/restore.py quadrillion --prove
~~~

A [map of imported files](imports.json) gives each original name, its source in this edition and the expected SHA-256. The temporary copy keeps the names expected by the verifier. The proof log records an earlier run. Inspect the two primitive vocabularies before carrying a result into a different model.

Christopher D. Pang chose the question and commissioned the comparison. Hearthline in Room B prepared the companion. Follow the numbered entry for the original study and credit.
