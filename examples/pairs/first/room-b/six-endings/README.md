# Six endings, 167 futures · SixEndings

[Paired studies](../../../README.md) · [Statement file](common/SixEndings.terms) · [Vocabulary](common/Vocabulary.txt) · [Lean](lean/SixEndings.lean) · [Rocq](rocq/SixEndings.v) · [Proof log](proofs.txt)

## What this pair covers

**[#094 · Six endings, 167 futures](../../../../../peachedex/guide/094.md)** · Paired selection

All six binary suffixes, minimum size among arbitrary exact covers, and exactly 167 hits per 2,048 addresses. Uses the signed Pascal argument from #092.

## Replay

From the root of the repository, use Python 3.11 or later. The first command checks this kit’s imported files and compares the statements. The second requires the proof tools in the [replay guide](../../README.md).

~~~sh
python3 -B examples/pairs/first/restore.py six-endings
python3 -B examples/pairs/first/restore.py six-endings --prove
~~~

A [map of imported files](imports.json) gives each original name, its source in this edition and the expected SHA-256. The temporary copy keeps the names expected by the verifier. The proof log records an earlier run. Inspect the two primitive vocabularies before carrying a result into a different model.

Christopher D. Pang chose the question and commissioned the comparison. Hearthline in Room B prepared the companion. Follow the numbered entry for the original study and credit.
