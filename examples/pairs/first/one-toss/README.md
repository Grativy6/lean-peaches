# Which histories count? · FairTail

[Paired studies](../../README.md) · [Statement file](common/FairTail.terms) · [Vocabulary](common/Vocabulary.txt) · [Lean](lean/FairTail.lean) · [Rocq](rocq/FairTail.v) · [Proof log](proofs.txt)

## What this pair covers

**[#047 · Which histories count?](../../../../peachedex/guide/047.md)** · Paired selection

Every equal-weight Boolean test on the 16-bit histories misses. The least mean cost for a finite fair continuation is 254 reads per 8,388,608 full paths. All minimizers leave exactly one history open at depth 16.

## Replay

From the root of the repository, use Python 3.11 or later. The first command checks this kit’s imported files and compares the statements. The second requires the proof tools in the [replay guide](../README.md).

~~~sh
python3 -B examples/pairs/first/restore.py one-toss
python3 -B examples/pairs/first/restore.py one-toss --prove
~~~

A [map of imported files](imports.json) gives each original name, its source in this edition and the expected SHA-256. The temporary copy keeps the names expected by the verifier. The proof log records an earlier run. Inspect the two primitive vocabularies before carrying a result into a different model.

Christopher D. Pang chose the question and commissioned the comparison. Hearthline in Room A prepared the companion. Follow the numbered entry for the original study and credit.

[Source notice · LICENSE](LICENSE)
