# The thirty-third digit · FourStreams

[Paired studies](../../../README.md) · [Statement file](common/FourStreams.terms) · [Vocabulary](common/Vocabulary.txt) · [Lean](lean/FourStreams.lean) · [Rocq](rocq/FourStreams.v) · [Proof log](proofs.txt)

## What this pair covers

**[#103 · The thirty-third digit](../../../../../peachedex/guide/103.md)** · Paired selection

Same four roots, 11 and 27 inherited ones. The first extra requests that defeat every start are 20, 16, 6 and 1. The one-winner guarantee now covers 33,554,443 row bits at eighteen swaps and 33,554,444 at twenty.

## Replay

From the root of the repository, use Python 3.11 or later. The first command checks this kit’s imported files and compares the statements. The second requires the proof tools in the [replay guide](../../README.md).

~~~sh
python3 -B examples/pairs/first/restore.py four-streams
python3 -B examples/pairs/first/restore.py four-streams --prove
~~~

A [map of imported files](imports.json) gives each original name, its source in this edition and the expected SHA-256. The temporary copy keeps the names expected by the verifier. The proof log records an earlier run. Inspect the two primitive vocabularies before carrying a result into a different model.

Christopher D. Pang chose the question and commissioned the comparison. Hearthline in Room B prepared the companion. Follow the numbered entry for the original study and credit.
