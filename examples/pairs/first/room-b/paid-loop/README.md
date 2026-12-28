# The Price of Honesty · PaidCycle

[Paired studies](../../../README.md) · [Statement file](common/PaidCycle.terms) · [Vocabulary](common/Vocabulary.txt) · [Lean](lean/PaidCycle.lean) · [Rocq](rocq/PaidCycle.v) · [Proof log](proofs.txt)

## What this pair covers

**[#020 · The Price of Honesty](../../../../../peachedex/guide/020.md)** · Paired selection

A reachable positive cycle iff cost equal to the cover length is attained for zero-or-one charges. Rocq proves the counting direction by distinct departures.

## Replay

From the root of the repository, use Python 3.11 or later. The first command checks this kit’s imported files and compares the statements. The second requires the proof tools in the [replay guide](../../README.md).

~~~sh
python3 -B examples/pairs/first/restore.py paid-loop
python3 -B examples/pairs/first/restore.py paid-loop --prove
~~~

A [map of imported files](imports.json) gives each original name, its source in this edition and the expected SHA-256. The temporary copy keeps the names expected by the verifier. The proof log records an earlier run. Inspect the two primitive vocabularies before carrying a result into a different model.

Christopher D. Pang chose the question and commissioned the comparison. Hearthline in Room B prepared the companion. Follow the numbered entry for the original study and credit.
