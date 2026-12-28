# The narrow search · BranchCost

[Paired studies](../../../README.md) · [Statement file](common/BranchCost.terms) · [Vocabulary](common/Vocabulary.txt) · [Lean](lean/BranchCost.lean) · [Rocq](rocq/BranchCost.v) · [Proof log](proofs.txt)

## What this pair covers

**[#084 · The narrow search](../../../../../peachedex/guide/084.md)** · Paired selection

Full original odd search and exact power-flag support. A context-dependent color plus a power flag costs 2L/(k+1) replies, never past the receiver window. Sender work is separate.

## Replay

From the root of the repository, use Python 3.11 or later. The first command checks this kit’s imported files and compares the statements. The second requires the proof tools in the [replay guide](../../README.md).

~~~sh
python3 -B examples/pairs/first/restore.py narrow-search
python3 -B examples/pairs/first/restore.py narrow-search --prove
~~~

A [map of imported files](imports.json) gives each original name, its source in this edition and the expected SHA-256. The temporary copy keeps the names expected by the verifier. The proof log records an earlier run. Inspect the two primitive vocabularies before carrying a result into a different model.

Christopher D. Pang chose the question and commissioned the comparison. Hearthline in Room B prepared the companion. Follow the numbered entry for the original study and credit.
