# Forty-four in a row · LastTwo

[Paired studies](../../../README.md) · [Statement file](common/LastTwo.terms) · [Vocabulary](common/Vocabulary.txt) · [Lean](lean/LastTwo.lean) · [Rocq](rocq/LastTwo.v) · [Proof log](proofs.txt)

## What this pair covers

**[#012 · Forty-four in a row](../../../../../peachedex/guide/012.md)** · Paired selection

One loss in every 45. At length 44 the two local tests reduce to two offsets. The depth-72 event is redundant there, and the exact low-prefix price is still 76 bits.

## Replay

From the root of the repository, use Python 3.11 or later. The first command checks this kit’s imported files and compares the statements. The second requires the proof tools in the [replay guide](../../README.md).

~~~sh
python3 -B examples/pairs/first/restore.py forty-four
python3 -B examples/pairs/first/restore.py forty-four --prove
~~~

A [map of imported files](imports.json) gives each original name, its source in this edition and the expected SHA-256. The temporary copy keeps the names expected by the verifier. The proof log records an earlier run. Inspect the two primitive vocabularies before carrying a result into a different model.

Christopher D. Pang chose the question and commissioned the comparison. Hearthline in Room B prepared the companion. Follow the numbered entry for the original study and credit.
