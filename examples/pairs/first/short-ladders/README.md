# Eighteen ladders · ShortLadders

[Paired studies](../../README.md) · [Statement file](common/ShortLadders.terms) · [Vocabulary](common/Vocabulary.txt) · [Lean](lean/ShortLadders.lean) · [Rocq](rocq/ShortLadders.v) · [Proof log](proofs.txt)

## What this pair covers

**[#085 · Eighteen ladders](../../../../peachedex/guide/085.md)** · Paired selection

Exact double-log threshold for all allowances and a smaller explicit ceiling for k ≥ 2. At 18 changes, five count zeros cap six-bit row endings at 18. From six zeros onward there are 17. From eight on there are 18 byte endings. Only 37 and 165 share six bits. Every listed byte can pass arbitrarily late.

## Replay

From the root of the repository, use Python 3.11 or later. The first command checks this kit’s imported files and compares the statements. The second requires the proof tools in the [replay guide](../README.md).

~~~sh
python3 -B examples/pairs/first/restore.py short-ladders
python3 -B examples/pairs/first/restore.py short-ladders --prove
~~~

A [map of imported files](imports.json) gives each original name, its source in this edition and the expected SHA-256. The temporary copy keeps the names expected by the verifier. The proof log records an earlier run. Inspect the two primitive vocabularies before carrying a result into a different model.

Christopher D. Pang chose the question and commissioned the comparison. Hearthline in Room A prepared the companion. Follow the numbered entry for the original study and credit.

[Source notice · LICENSE](LICENSE)
