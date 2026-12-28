# Did the pace change? · NineteenSteps

[Paired studies](../../../README.md) · [Statement file](common/NineteenSteps.terms) · [Vocabulary](common/Vocabulary.txt) · [Lean](lean/NineteenSteps.lean) · [Rocq](rocq/NineteenSteps.v) · [Proof log](proofs.txt)

## What this pair covers

**[#050 · Did the pace change?](../../../../../peachedex/guide/050.md)** · Paired selection

The observed-face rule at 16 gaps. All positive initial payments up to one half stop at 19. Quiet attains exactly [0,1).

## Replay

From the root of the repository, use Python 3.11 or later. The first command checks this kit’s imported files and compares the statements. The second requires the proof tools in the [replay guide](../../README.md).

~~~sh
python3 -B examples/pairs/first/restore.py pace-rule
python3 -B examples/pairs/first/restore.py pace-rule --prove
~~~

A [map of imported files](imports.json) gives each original name, its source in this edition and the expected SHA-256. The temporary copy keeps the names expected by the verifier. The proof log records an earlier run. Inspect the two primitive vocabularies before carrying a result into a different model.

Christopher D. Pang chose the question and commissioned the comparison. Hearthline in Room B prepared the companion. Follow the numbered entry for the original study and credit.
