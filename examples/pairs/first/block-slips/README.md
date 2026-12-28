# The price of a block · BlockSlips

[Paired studies](../../README.md) · [Statement file](common/BlockSlips.terms) · [Vocabulary](common/Vocabulary.txt) · [Lean](lean/BlockSlips.lean) · [Rocq](rocq/BlockSlips.v) · [Proof log](proofs.txt)

## What this pair covers

**[#135 · The price of a block](../../../../peachedex/guide/135.md)** · Paired selection

Exact five-bit and nine-bit prices, now on one message for all plans. At four suffix bits 19 prefix names cost 45 revisions. With 26, changing 17 of 289 is optimal. Every intermediate price and recovery formula is checked.

## Replay

From the root of the repository, use Python 3.11 or later. The first command checks this kit’s imported files and compares the statements. The second requires the proof tools in the [replay guide](../README.md).

~~~sh
python3 -B examples/pairs/first/restore.py block-slips
python3 -B examples/pairs/first/restore.py block-slips --prove
~~~

A [map of imported files](imports.json) gives each original name, its source in this edition and the expected SHA-256. The temporary copy keeps the names expected by the verifier. The proof log records an earlier run. Inspect the two primitive vocabularies before carrying a result into a different model.

Christopher D. Pang chose the question and commissioned the comparison. Hearthline in Room A prepared the companion. Follow the numbered entry for the original study and credit.

[Source notice · LICENSE](LICENSE)
