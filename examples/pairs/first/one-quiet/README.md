# When a finish becomes a stop · OneQuiet

[Paired studies](../../README.md) · [Statement file](common/OneQuiet.terms) · [Vocabulary](common/Vocabulary.txt) · [Lean](lean/OneQuiet.lean) · [Rocq](rocq/OneQuiet.v) · [Proof log](proofs.txt)

## What this pair covers

**[#045 · When a finish becomes a stop](../../../../peachedex/guide/045.md)** · Paired selection

The population minimum and stop at 19. A change p+1 gaps later costs at least 2^p cases per current history, and that suffices. Only keeping three of the five quiet cases leaves a change at 19 possible.

## Replay

From the root of the repository, use Python 3.11 or later. The first command checks this kit’s imported files and compares the statements. The second requires the proof tools in the [replay guide](../README.md).

~~~sh
python3 -B examples/pairs/first/restore.py one-quiet
python3 -B examples/pairs/first/restore.py one-quiet --prove
~~~

A [map of imported files](imports.json) gives each original name, its source in this edition and the expected SHA-256. The temporary copy keeps the names expected by the verifier. The proof log records an earlier run. Inspect the two primitive vocabularies before carrying a result into a different model.

Christopher D. Pang chose the question and commissioned the comparison. Hearthline in Room A prepared the companion. Follow the numbered entry for the original study and credit.

[Source notice · LICENSE](LICENSE)
