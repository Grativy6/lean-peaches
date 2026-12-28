# 44 for the wrong reason · LaterLabels

[Paired studies](../../../README.md) · [Statement file](common/LaterLabels.terms) · [Vocabulary](common/Vocabulary.txt) · [Lean](lean/LaterLabels.lean) · [Rocq](rocq/LaterLabels.v) · [Proof log](proofs.txt)

## What this pair covers

**[#110 · 44 for the wrong reason](../../../../../peachedex/guide/110.md)** · Paired selection

Every width, depth and cutoff at 14 or 46 swaps. The sharp second tests need nine and two extra zeros respectively. Lean transfers the square-fit count, Rocq proves persistence from ordinary endings.

## Replay

From the root of the repository, use Python 3.11 or later. The first command checks this kit’s imported files and compares the statements. The second requires the proof tools in the [replay guide](../../README.md).

~~~sh
python3 -B examples/pairs/first/restore.py false-totals
python3 -B examples/pairs/first/restore.py false-totals --prove
~~~

A [map of imported files](imports.json) gives each original name, its source in this edition and the expected SHA-256. The temporary copy keeps the names expected by the verifier. The proof log records an earlier run. Inspect the two primitive vocabularies before carrying a result into a different model.

Christopher D. Pang chose the question and commissioned the comparison. Hearthline in Room B prepared the companion. Follow the numbered entry for the original study and credit.
