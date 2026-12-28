# Can You Break It? · ThirdRow

[Paired studies](../../README.md) · [Statement file](common/ThirdRow.terms) · [Vocabulary](common/Vocabulary.txt) · [Lean](lean/ThirdRow.lean) · [Rocq](rocq/ThirdRow.v) · [Proof log](proofs.txt)

## What this pair covers

**[#033 · Can You Break It?](../../../../peachedex/guide/033.md)** · Paired selection

Exact prime checklist. Skipping equality admits exactly the squares of primes as false positives.

**[#043 · Two Beats Early](../../../../peachedex/guide/043.md)** · Paired selection

Unique light triple for any width. Dropping equality only in the last prime test creates a false third-row repetition at 17.

## Replay

From the root of the repository, use Python 3.11 or later. The first command checks this kit’s imported files and compares the statements. The second requires the proof tools in the [replay guide](../README.md).

~~~sh
python3 -B examples/pairs/first/restore.py pulses
python3 -B examples/pairs/first/restore.py pulses --prove
~~~

A [map of imported files](imports.json) gives each original name, its source in this edition and the expected SHA-256. The temporary copy keeps the names expected by the verifier. The proof log records an earlier run. Inspect the two primitive vocabularies before carrying a result into a different model.

Christopher D. Pang chose the question and commissioned the comparison. Hearthline in Room A prepared the companion. Follow the numbered entry for the original study and credit.

[Source notice · LICENSE](LICENSE)
