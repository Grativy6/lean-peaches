# Two stripes counted exactly · ThirteenChecks

[Paired studies](../../../README.md) · [Statement file](common/ThirteenChecks.terms) · [Vocabulary](common/Vocabulary.txt) · [Lean](lean/ThirteenChecks.lean) · [Rocq](rocq/ThirteenChecks.v) · [Proof log](proofs.txt)

## What this pair covers

**[#146 · Two stripes counted exactly](../../../../../peachedex/guide/146.md)** · Paired selection

Exact binary root counts for 0 through 2048. Maximum full stretch 44, first start 6063. Of twenty relevant #118 checks, thirteen suffice and are necessary to exclude the 47 remaining earlier starts.

## Replay

From the root of the repository, use Python 3.11 or later. The first command checks this kit’s imported files and compares the statements. The second requires the proof tools in the [replay guide](../../README.md).

~~~sh
python3 -B examples/pairs/first/restore.py small-census
python3 -B examples/pairs/first/restore.py small-census --prove
~~~

A [map of imported files](imports.json) gives each original name, its source in this edition and the expected SHA-256. The temporary copy keeps the names expected by the verifier. The proof log records an earlier run. Inspect the two primitive vocabularies before carrying a result into a different model.

Christopher D. Pang chose the question and commissioned the comparison. Hearthline in Room B prepared the companion. Follow the numbered entry for the original study and credit.
