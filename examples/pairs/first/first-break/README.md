# The first prime that has to go · FirstChange

[Paired studies](../../README.md) · [Statement file](common/FirstChange.terms) · [Vocabulary](common/Vocabulary.txt) · [Lean](lean/FirstChange.lean) · [Rocq](rocq/FirstChange.v) · [Proof log](proofs.txt)

## What this pair covers

**[#071 · The first prime that has to go](../../../../peachedex/guide/071.md)** · Paired selection

Every row from 2 to 819 has a growing shortest list. At 820 the exact repair needs a spare at three or four. To teach the four possible sixth primes takes three examples on seven positions or four on six. The all-row spare bound stays open.

## Replay

From the root of the repository, use Python 3.11 or later. The first command checks this kit’s imported files and compares the statements. The second requires the proof tools in the [replay guide](../README.md).

~~~sh
python3 -B examples/pairs/first/restore.py first-break
python3 -B examples/pairs/first/restore.py first-break --prove
~~~

A [map of imported files](imports.json) gives each original name, its source in this edition and the expected SHA-256. The temporary copy keeps the names expected by the verifier. The proof log records an earlier run. Inspect the two primitive vocabularies before carrying a result into a different model.

Christopher D. Pang chose the question and commissioned the comparison. Hearthline in Room A prepared the companion. Follow the numbered entry for the original study and credit.

[Source notice · LICENSE](LICENSE)
