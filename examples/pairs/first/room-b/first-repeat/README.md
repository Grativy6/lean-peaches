# Five in a row, never six · FirstRepeat

[Paired studies](../../../README.md) · [Statement file](common/FirstRepeat.terms) · [Vocabulary](common/Vocabulary.txt) · [Lean](lean/FirstRepeat.lean) · [Rocq](rocq/FirstRepeat.v) · [Proof log](proofs.txt)

## What this pair covers

**[#014 · Five in a row, never six](../../../../../peachedex/guide/014.md)** · Paired selection

Every binary pattern and every window length. The first neighbor repeat at a positive even index d forces both end colors at exactly d+2 places. The original five-run and six guarantee follow.

## Replay

From the root of the repository, use Python 3.11 or later. The first command checks this kit’s imported files and compares the statements. The second requires the proof tools in the [replay guide](../../README.md).

~~~sh
python3 -B examples/pairs/first/restore.py first-repeat
python3 -B examples/pairs/first/restore.py first-repeat --prove
~~~

A [map of imported files](imports.json) gives each original name, its source in this edition and the expected SHA-256. The temporary copy keeps the names expected by the verifier. The proof log records an earlier run. Inspect the two primitive vocabularies before carrying a result into a different model.

Christopher D. Pang chose the question and commissioned the comparison. Hearthline in Room B prepared the companion. Follow the numbered entry for the original study and credit.
