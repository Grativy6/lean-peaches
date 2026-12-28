# The other count · CountRivals

[Paired studies](../../README.md) · [Statement file](common/CountRivals.terms) · [Vocabulary](common/Vocabulary.txt) · [Lean](lean/CountRivals.lean) · [Rocq](rocq/CountRivals.v) · [Proof log](proofs.txt)

## What this pair covers

**[#099 · The other count](../../../../peachedex/guide/099.md)** · Paired selection

At row 27 and seven swaps, −2 resolves the two candidates. Of 2,048 useful subpanels, ten isolate only the actual answer. With one blank and one error the two guarantees coincide. Exactly two shortest schedules of nine work.

## Replay

From the root of the repository, use Python 3.11 or later. The first command checks this kit’s imported files and compares the statements. The second requires the proof tools in the [replay guide](../README.md).

~~~sh
python3 -B examples/pairs/first/restore.py count-rivals
python3 -B examples/pairs/first/restore.py count-rivals --prove
~~~

A [map of imported files](imports.json) gives each original name, its source in this edition and the expected SHA-256. The temporary copy keeps the names expected by the verifier. The proof log records an earlier run. Inspect the two primitive vocabularies before carrying a result into a different model.

Christopher D. Pang chose the question and commissioned the comparison. Hearthline in Room A prepared the companion. Follow the numbered entry for the original study and credit.

[Source notice · LICENSE](LICENSE)
