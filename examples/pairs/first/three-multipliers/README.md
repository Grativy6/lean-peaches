# One place left for a prime · ThreeMultipliers

[Paired studies](../../README.md) · [Statement file](common/ThreeMultipliers.terms) · [Vocabulary](common/Vocabulary.txt) · [Lean](lean/ThreeMultipliers.lean) · [Rocq](rocq/ThreeMultipliers.v) · [Proof log](proofs.txt)

## What this pair covers

**[#137 · One place left for a prime](../../../../peachedex/guide/137.md)** · Paired selection

At most one prime-exponent row above 16. Lean closes the two #106 counting inputs Rocq uses. Every later base in the three main families exceeds 100.

**[#139 · The same four bits](../../../../peachedex/guide/139.md)** · Paired selection

Any later prime-power hit has remainders 1 modulo 16 and 6,435. At most one, with #106’s explicit inputs in Rocq. Arbitrarily late misses can match any odd screen and low count depth.

**[#141 · The second question](../../../../peachedex/guide/141.md)** · Paired selection

All four possible records, including the large-base extension at multiplier 32. Lean closes the two #106 counting inputs Rocq uses. Sharp fixed-panel costs with perfect replies, one blank or one wrong answer.

## Replay

From the root of the repository, use Python 3.11 or later. The first command checks this kit’s imported files and compares the statements. The second requires the proof tools in the [replay guide](../README.md).

~~~sh
python3 -B examples/pairs/first/restore.py three-multipliers
python3 -B examples/pairs/first/restore.py three-multipliers --prove
~~~

A [map of imported files](imports.json) gives each original name, its source in this edition and the expected SHA-256. The temporary copy keeps the names expected by the verifier. The proof log records an earlier run. Inspect the two primitive vocabularies before carrying a result into a different model.

Christopher D. Pang chose the question and commissioned the comparison. Hearthline in Room A prepared the companion. Follow the numbered entry for the original study and credit.

[Source notice · LICENSE](LICENSE)
