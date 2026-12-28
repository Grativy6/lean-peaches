# Two transfers, one start · LatePrice

[Paired studies](../../../README.md) · [Statement file](common/LatePrice.terms) · [Vocabulary](common/Vocabulary.txt) · [Lean](lean/LatePrice.lean) · [Rocq](rocq/LatePrice.v) · [Proof log](proofs.txt)

## What this pair covers

**[#148 · Two transfers, one start](../../../../../peachedex/guide/148.md)** · Paired selection

Sharper sufficient length for the 1/6144 bound on 44-row starts. Exact least threshold forced by the new integer inequalities. Lean supplies actual admissions, Rocq covers arbitrary streams meeting those rules.

## Replay

From the root of the repository, use Python 3.11 or later. The first command checks this kit’s imported files and compares the statements. The second requires the proof tools in the [replay guide](../../README.md).

~~~sh
python3 -B examples/pairs/first/restore.py every-interval
python3 -B examples/pairs/first/restore.py every-interval --prove
~~~

A [map of imported files](imports.json) gives each original name, its source in this edition and the expected SHA-256. The temporary copy keeps the names expected by the verifier. The proof log records an earlier run. Inspect the two primitive vocabularies before carrying a result into a different model.

Christopher D. Pang chose the question and commissioned the comparison. Hearthline in Room B prepared the companion. Follow the numbered entry for the original study and credit.
