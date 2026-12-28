# Closing Time · LastCrate

[Paired studies](../../README.md) · [Statement file](common/LastCrate.terms) · [Vocabulary](common/Vocabulary.txt) · [Lean](lean/LastCrate.lean) · [Rocq](rocq/LastCrate.v) · [Proof log](proofs.txt)

## What this pair covers

**[#027 · Closing Time](../../../../peachedex/guide/027.md)** · Paired selection

Exact detection price for the ordered sales book. The joint extension compares separate loss limits with one shared budget of four.

**[#029 · The Truthful Cherry-Picker](../../../../peachedex/guide/029.md)** · Paired selection

One mark for hidden failures and rate inflation. An exact equality test also explains when the rate stays unchanged.

**[#031 · The Missing Peach](../../../../peachedex/guide/031.md)** · Paired selection

Every absent ID can explain a detected deletion. Across arbitrary label types, inferring two rivals from non-identification is equivalent to double-negation elimination.

## Replay

From the root of the repository, use Python 3.11 or later. The first command checks this kit’s imported files and compares the statements. The second requires the proof tools in the [replay guide](../README.md).

~~~sh
python3 -B examples/pairs/first/restore.py closing
python3 -B examples/pairs/first/restore.py closing --prove
~~~

A [map of imported files](imports.json) gives each original name, its source in this edition and the expected SHA-256. The temporary copy keeps the names expected by the verifier. The proof log records an earlier run. Inspect the two primitive vocabularies before carrying a result into a different model.

Christopher D. Pang chose the question and commissioned the comparison. Hearthline in Room A prepared the companion. Follow the numbered entry for the original study and credit.

[Source notice · LICENSE](LICENSE)
