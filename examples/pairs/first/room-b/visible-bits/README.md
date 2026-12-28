# Four bits to remember · PublicCounter

[Paired studies](../../../README.md) · [Statement file](common/PublicCounter.terms) · [Vocabulary](common/Vocabulary.txt) · [Lean](lean/PublicCounter.lean) · [Rocq](rocq/PublicCounter.v) · [Proof log](proofs.txt)

## What this pair covers

**[#092 · Four bits to remember](../../../../../peachedex/guide/092.md)** · Paired selection

Every positive precision at 16 swaps. Exact future period, standalone cost b+4 and public-reading cost 4. At zero precision no state is needed.

## Replay

From the root of the repository, use Python 3.11 or later. The first command checks this kit’s imported files and compares the statements. The second requires the proof tools in the [replay guide](../../README.md).

~~~sh
python3 -B examples/pairs/first/restore.py visible-bits
python3 -B examples/pairs/first/restore.py visible-bits --prove
~~~

A [map of imported files](imports.json) gives each original name, its source in this edition and the expected SHA-256. The temporary copy keeps the names expected by the verifier. The proof log records an earlier run. Inspect the two primitive vocabularies before carrying a result into a different model.

Christopher D. Pang chose the question and commissioned the comparison. Hearthline in Room B prepared the companion. Follow the numbered entry for the original study and credit.
