# Eleven swaps · SevenLamps

[Paired studies](../../README.md) · [Statement file](common/SevenLamps.terms) · [Vocabulary](common/Vocabulary.txt) · [Lean](lean/SevenLamps.lean) · [Rocq](rocq/SevenLamps.v) · [Proof log](proofs.txt)

## What this pair covers

**[#077 · Eleven swaps](../../../../peachedex/guide/077.md)** · Paired selection

Exactly 23 runs at limit 11 over all natural rows. The 173-candidate list joins the hidden-allowance tests.

**[#079 · Thirteen swaps](../../../../peachedex/guide/079.md)** · Paired selection

Exactly twelve low bits on the limit-13 roster. Across both rosters, naming the paying limit costs six adaptive or eight fixed probes in the first 23 positions.

## Replay

From the root of the repository, use Python 3.11 or later. The first command checks this kit’s imported files and compares the statements. The second requires the proof tools in the [replay guide](../README.md).

~~~sh
python3 -B examples/pairs/first/restore.py seven-lamps
python3 -B examples/pairs/first/restore.py seven-lamps --prove
~~~

A [map of imported files](imports.json) gives each original name, its source in this edition and the expected SHA-256. The temporary copy keeps the names expected by the verifier. The proof log records an earlier run. Inspect the two primitive vocabularies before carrying a result into a different model.

Christopher D. Pang chose the question and commissioned the comparison. Hearthline in Room A prepared the companion. Follow the numbered entry for the original study and credit.

[Source notice · LICENSE](LICENSE)
