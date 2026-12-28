# Seven questions · LostRound

[Paired studies](../../../README.md) · [Statement file](common/LostRound.terms) · [Vocabulary](common/Vocabulary.txt) · [Lean](lean/LostRound.lean) · [Rocq](rocq/LostRound.v) · [Proof log](proofs.txt)

## What this pair covers

**[#090 · Seven questions](../../../../../peachedex/guide/090.md)** · Paired selection

Adaptive threshold tests. Every budget t ≥ 2 loses exactly one quarter of capacity if only t−1 rounds are available. Seven probes cover 96 versus 128.

## Replay

From the root of the repository, use Python 3.11 or later. The first command checks this kit’s imported files and compares the statements. The second requires the proof tools in the [replay guide](../../README.md).

~~~sh
python3 -B examples/pairs/first/restore.py one-round
python3 -B examples/pairs/first/restore.py one-round --prove
~~~

A [map of imported files](imports.json) gives each original name, its source in this edition and the expected SHA-256. The temporary copy keeps the names expected by the verifier. The proof log records an earlier run. Inspect the two primitive vocabularies before carrying a result into a different model.

Christopher D. Pang chose the question and commissioned the comparison. Hearthline in Room B prepared the companion. Follow the numbered entry for the original study and credit.
