# The first step out · FirstExitPrice

[Paired studies](../../README.md) · [Statement file](common/FirstExitPrice.terms) · [Vocabulary](common/Vocabulary.txt) · [Lean](lean/FirstExitPrice.lean) · [Rocq](rocq/FirstExitPrice.v) · [Proof log](proofs.txt)

## What this pair covers

**[#009 · The first step out](../../../../peachedex/guide/009.md)** · Paired selection

All 510 odd allowances from 5 through 1,023, all rows. After halfway, a hit forces n+1 to divide half the LCM. At 17 changes the exact divisor and size-only zero prices are 12 and 25. The two-factor comparison at 1,023 first succeeds at 253 low bits of the stated displacement.

## Replay

From the root of the repository, use Python 3.11 or later. The first command checks this kit’s imported files and compares the statements. The second requires the proof tools in the [replay guide](../README.md).

~~~sh
python3 -B examples/pairs/first/restore.py first-exit
python3 -B examples/pairs/first/restore.py first-exit --prove
~~~

A [map of imported files](imports.json) gives each original name, its source in this edition and the expected SHA-256. The temporary copy keeps the names expected by the verifier. The proof log records an earlier run. Inspect the two primitive vocabularies before carrying a result into a different model.

Christopher D. Pang chose the question and commissioned the comparison. Hearthline in Room A prepared the companion. Follow the numbered entry for the original study and credit.

[Source notice · LICENSE](LICENSE)
