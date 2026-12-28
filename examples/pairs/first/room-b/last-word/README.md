# Seventeen slots · FewerZeros

[Paired studies](../../../README.md) · [Statement file](common/FewerZeros.terms) · [Vocabulary](common/Vocabulary.txt) · [Lean](lean/FewerZeros.lean) · [Rocq](rocq/FewerZeros.v) · [Proof log](proofs.txt)

## What this pair covers

**[#106 · Seventeen slots](../../../../../peachedex/guide/106.md)** · Paired selection

At 16, 18 and 20 swaps there are at most 17, 19 and 21 hits. Four, five or six chosen bits distinguish the candidate endings. Every fixed depth still admits arbitrarily late misses on each ending.

**[#108 · The long pause](../../../../../peachedex/guide/108.md)** · Paired selection

Each distinct miss passing the moving 16-swap test lowers the cap of 17 by one. The threshold falls from 10u to ⌈9.90u⌉. The 9.89 obstruction concerns these estimates alone.

## Replay

From the root of the repository, use Python 3.11 or later. The first command checks this kit’s imported files and compares the statements. The second requires the proof tools in the [replay guide](../../README.md).

~~~sh
python3 -B examples/pairs/first/restore.py last-word
python3 -B examples/pairs/first/restore.py last-word --prove
~~~

A [map of imported files](imports.json) gives each original name, its source in this edition and the expected SHA-256. The temporary copy keeps the names expected by the verifier. The proof log records an earlier run. Inspect the two primitive vocabularies before carrying a result into a different model.

Christopher D. Pang chose the question and commissioned the comparison. Hearthline in Room B prepared the companion. Follow the numbered entry for the original study and credit.
