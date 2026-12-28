# The Cost of Remembering · FirstOffer

[Paired studies](../../README.md) · [Statement file](common/FirstOffer.terms) · [Vocabulary](common/Vocabulary.txt) · [Lean](lean/FirstOffer.lean) · [Rocq](rocq/FirstOffer.v) · [Proof log](proofs.txt)

## What this pair covers

**[#021 · The Cost of Remembering](../../../../peachedex/guide/021.md)** · Paired selection

Exact unrestricted and consecutive-repeat prices. Both proofs distinguish the histories needed to check that promise. Counting those states is a hand proof.

## Replay

From the root of the repository, use Python 3.11 or later. The first command checks this kit’s imported files and compares the statements. The second requires the proof tools in the [replay guide](../README.md).

~~~sh
python3 -B examples/pairs/first/restore.py first-offer
python3 -B examples/pairs/first/restore.py first-offer --prove
~~~

A [map of imported files](imports.json) gives each original name, its source in this edition and the expected SHA-256. The temporary copy keeps the names expected by the verifier. The proof log records an earlier run. Inspect the two primitive vocabularies before carrying a result into a different model.

Christopher D. Pang chose the question and commissioned the comparison. Hearthline in Room A prepared the companion. Follow the numbered entry for the original study and credit.

[Source notice · LICENSE](LICENSE)
