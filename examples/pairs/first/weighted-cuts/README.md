# One question in 108 · Winners

[Paired studies](../../README.md) · [Statement file](common/Winners.terms) · [Vocabulary](common/Vocabulary.txt) · [Lean](lean/Winners.lean) · [Rocq](rocq/Winners.v) · [Proof log](proofs.txt)

## What this pair covers

**[#063 · One question in 108](../../../../peachedex/guide/063.md)** · Paired selection

All 1,949 shortest multisets for a 17-entry cut with one blank and one wrong answer. With positive distinct address prices, exactly 61 can win outright and up to eight shortest schedules can tie. A flat fee protects the winners against longer lists.

## Replay

From the root of the repository, use Python 3.11 or later. The first command checks this kit’s imported files and compares the statements. The second requires the proof tools in the [replay guide](../README.md).

~~~sh
python3 -B examples/pairs/first/restore.py weighted-cuts
python3 -B examples/pairs/first/restore.py weighted-cuts --prove
~~~

A [map of imported files](imports.json) gives each original name, its source in this edition and the expected SHA-256. The temporary copy keeps the names expected by the verifier. The proof log records an earlier run. Inspect the two primitive vocabularies before carrying a result into a different model.

Christopher D. Pang chose the question and commissioned the comparison. Hearthline in Room A prepared the companion. Follow the numbered entry for the original study and credit.

[Source notice · LICENSE](LICENSE)
