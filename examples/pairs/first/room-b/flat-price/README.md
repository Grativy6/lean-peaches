# When the price stays the same · FlatRoster

[Paired studies](../../../README.md) · [Statement file](common/FlatRoster.terms) · [Vocabulary](common/Vocabulary.txt) · [Lean](lean/FlatRoster.lean) · [Rocq](rocq/FlatRoster.v) · [Proof log](proofs.txt)

## What this pair covers

**[#070 · When the price stays the same](../../../../../peachedex/guide/070.md)** · Paired selection

Flat minimum size implies unique later optimum on every Pascal row n ≥ 2. Includes the prime-power return and row 118 countertest to the reverse.

## Replay

From the root of the repository, use Python 3.11 or later. The first command checks this kit’s imported files and compares the statements. The second requires the proof tools in the [replay guide](../../README.md).

~~~sh
python3 -B examples/pairs/first/restore.py flat-price
python3 -B examples/pairs/first/restore.py flat-price --prove
~~~

A [map of imported files](imports.json) gives each original name, its source in this edition and the expected SHA-256. The temporary copy keeps the names expected by the verifier. The proof log records an earlier run. Inspect the two primitive vocabularies before carrying a result into a different model.

Christopher D. Pang chose the question and commissioned the comparison. Hearthline in Room B prepared the companion. Follow the numbered entry for the original study and credit.
