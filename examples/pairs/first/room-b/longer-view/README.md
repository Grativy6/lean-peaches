# Beyond every fixed multiple · LongerView

[Paired studies](../../../README.md) · [Statement file](common/LongerView.terms) · [Vocabulary](common/Vocabulary.txt) · [Lean](lean/LongerView.lean) · [Rocq](rocq/LongerView.v) · [Proof log](proofs.txt)

## What this pair covers

**[#128 · Beyond every fixed multiple](../../../../../peachedex/guide/128.md)** · Paired selection

Any later hit has k² < 58,905,625,000,000 n, improving to k² < 144n from 512 row bits. The two scalar rounding constants 241 and 144 are individually sharp.

**[#130 · Beyond every fixed multiple of k²](../../../../../peachedex/guide/130.md)** · Paired selection

For fixed t, every later hit eventually exceeds t k². Transfer the improved quadratic comparison at the last short row. A smaller scale and a least common multiple reduce the starting exponent to at most half the original, plus four.

## Replay

From the root of the repository, use Python 3.11 or later. The first command checks this kit’s imported files and compares the statements. The second requires the proof tools in the [replay guide](../../README.md).

~~~sh
python3 -B examples/pairs/first/restore.py longer-view
python3 -B examples/pairs/first/restore.py longer-view --prove
~~~

A [map of imported files](imports.json) gives each original name, its source in this edition and the expected SHA-256. The temporary copy keeps the names expected by the verifier. The proof log records an earlier run. Inspect the two primitive vocabularies before carrying a result into a different model.

Christopher D. Pang chose the question and commissioned the comparison. Hearthline in Room B prepared the companion. Follow the numbered entry for the original study and credit.
