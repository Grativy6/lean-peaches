# Three clocks · ClockTrio

[Paired studies](../../../README.md) · [Statement file](common/ClockTrio.terms) · [Vocabulary](common/Vocabulary.txt) · [Lean](lean/ClockTrio.lean) · [Rocq](rocq/ClockTrio.v) · [Proof log](proofs.txt)

## What this pair covers

**[#098 · Three clocks](../../../../../peachedex/guide/098.md)** · Paired selection

All valid triples rejecting 38, 47 and 142 are 19, 37 and 67 with the named periods. Both systems check the price of omitting any one of those rows.

## Replay

From the root of the repository, use Python 3.11 or later. The first command checks this kit’s imported files and compares the statements. The second requires the proof tools in the [replay guide](../../README.md).

~~~sh
python3 -B examples/pairs/first/restore.py three-clocks
python3 -B examples/pairs/first/restore.py three-clocks --prove
~~~

A [map of imported files](imports.json) gives each original name, its source in this edition and the expected SHA-256. The temporary copy keeps the names expected by the verifier. The proof log records an earlier run. Inspect the two primitive vocabularies before carrying a result into a different model.

Christopher D. Pang chose the question and commissioned the comparison. Hearthline in Room B prepared the companion. Follow the numbered entry for the original study and credit.
