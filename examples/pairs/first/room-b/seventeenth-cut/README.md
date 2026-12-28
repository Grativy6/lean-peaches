# The seventeenth cut · CutMenus

[Paired studies](../../../README.md) · [Statement file](common/CutMenus.terms) · [Vocabulary](common/Vocabulary.txt) · [Lean](lean/CutMenus.lean) · [Rocq](rocq/CutMenus.v) · [Proof log](proofs.txt)

## What this pair covers

**[#062 · The seventeenth cut](../../../../../peachedex/guide/062.md)** · Paired selection

All fourth addresses for arbitrary m ≥ 2 and known cut length d. At m = 16 the alternative 33 works precisely at 17.

**[#064 · The twelfth question](../../../../../peachedex/guide/064.md)** · Paired selection

Full twelve-question one-error recovery with the final 2. No grouping into the three specified four-question forms. Removing 2 gives a direct collision.

## Replay

From the root of the repository, use Python 3.11 or later. The first command checks this kit’s imported files and compares the statements. The second requires the proof tools in the [replay guide](../../README.md).

~~~sh
python3 -B examples/pairs/first/restore.py seventeenth-cut
python3 -B examples/pairs/first/restore.py seventeenth-cut --prove
~~~

A [map of imported files](imports.json) gives each original name, its source in this edition and the expected SHA-256. The temporary copy keeps the names expected by the verifier. The proof log records an earlier run. Inspect the two primitive vocabularies before carrying a result into a different model.

Christopher D. Pang chose the question and commissioned the comparison. Hearthline in Room B prepared the companion. Follow the numbered entry for the original study and credit.
