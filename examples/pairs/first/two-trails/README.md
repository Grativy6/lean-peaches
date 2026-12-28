# Did anyone check 17 twice? · TwoTrails

[Paired studies](../../README.md) · [Statement file](common/TwoTrails.terms) · [Vocabulary](common/Vocabulary.txt) · [Lean](lean/TwoTrails.lean) · [Rocq](rocq/TwoTrails.v) · [Proof log](proofs.txt)

## What this pair covers

**[#001 · Did anyone check 17 twice?](../../../../peachedex/guide/001.md)** · Paired selection

All four original trails computed from parent records. A second match is yes, no, no and open. The smallest receipts cost 4, 0, 2 and 4 records. For any N, a copy with a two-record receipt may take N queries to find. The input describes declared sources only.

## Replay

From the root of the repository, use Python 3.11 or later. The first command checks this kit’s imported files and compares the statements. The second requires the proof tools in the [replay guide](../README.md).

~~~sh
python3 -B examples/pairs/first/restore.py two-trails
python3 -B examples/pairs/first/restore.py two-trails --prove
~~~

A [map of imported files](imports.json) gives each original name, its source in this edition and the expected SHA-256. The temporary copy keeps the names expected by the verifier. The proof log records an earlier run. Inspect the two primitive vocabularies before carrying a result into a different model.

Christopher D. Pang chose the question and commissioned the comparison. Hearthline in Room A prepared the companion. Follow the numbered entry for the original study and credit.

[Source notice · LICENSE](LICENSE)
