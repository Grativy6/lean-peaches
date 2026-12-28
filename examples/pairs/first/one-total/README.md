# Where did 17 come from? · OneTotal

[Paired studies](../../README.md) · [Statement file](common/OneTotal.terms) · [Vocabulary](common/Vocabulary.txt) · [Lean](lean/OneTotal.lean) · [Rocq](rocq/OneTotal.v) · [Proof log](proofs.txt)

## What this pair covers

**[#073 · Where did 17 come from?](../../../../peachedex/guide/073.md)** · Paired selection

Prime reports agree even as the subsets for 17 differ. All target totals and count error thresholds classified for the three designs from four weights. At every size from five, the target 2^(n−1)+8 always uses 2, 4 and 3 weights. Counting modulo three is optimal for a common recipe.

## Replay

From the root of the repository, use Python 3.11 or later. The first command checks this kit’s imported files and compares the statements. The second requires the proof tools in the [replay guide](../README.md).

~~~sh
python3 -B examples/pairs/first/restore.py one-total
python3 -B examples/pairs/first/restore.py one-total --prove
~~~

A [map of imported files](imports.json) gives each original name, its source in this edition and the expected SHA-256. The temporary copy keeps the names expected by the verifier. The proof log records an earlier run. Inspect the two primitive vocabularies before carrying a result into a different model.

Christopher D. Pang chose the question and commissioned the comparison. Hearthline in Room A prepared the companion. Follow the numbered entry for the original study and credit.

[Source notice · LICENSE](LICENSE)
