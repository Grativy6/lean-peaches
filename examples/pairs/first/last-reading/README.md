# When does a shift disappear? · FinalReading

[Paired studies](../../README.md) · [Statement file](common/FinalReading.terms) · [Vocabulary](common/Vocabulary.txt) · [Lean](lean/FinalReading.lean) · [Rocq](rocq/FinalReading.v) · [Proof log](proofs.txt)

## What this pair covers

**[#087 · When does a shift disappear?](../../../../peachedex/guide/087.md)** · Paired selection

Exact periods for every modulus. The last comparison is necessary at k ≥ 4 exactly when 2 or 3 divides m just once. Includes all smaller limits, late witnesses, half-turn parity and exact 5 vs 4 prices at wrap values 12 and 36.

## Replay

From the root of the repository, use Python 3.11 or later. The first command checks this kit’s imported files and compares the statements. The second requires the proof tools in the [replay guide](../README.md).

~~~sh
python3 -B examples/pairs/first/restore.py last-reading
python3 -B examples/pairs/first/restore.py last-reading --prove
~~~

A [map of imported files](imports.json) gives each original name, its source in this edition and the expected SHA-256. The temporary copy keeps the names expected by the verifier. The proof log records an earlier run. Inspect the two primitive vocabularies before carrying a result into a different model.

Christopher D. Pang chose the question and commissioned the comparison. Hearthline in Room A prepared the companion. Follow the numbered entry for the original study and credit.

[Source notice · LICENSE](LICENSE)
