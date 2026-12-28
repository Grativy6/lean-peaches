# Two readings and a missing bit · NextFlip

[Paired studies](../../README.md) · [Statement file](common/NextFlip.terms) · [Vocabulary](common/Vocabulary.txt) · [Lean](lean/NextFlip.lean) · [Rocq](rocq/NextFlip.v) · [Proof log](proofs.txt)

## What this pair covers

**[#093 · Two readings and a missing bit](../../../../peachedex/guide/093.md)** · Paired selection

Exact 2a + 2 forecast bits for every tail, even after an odd spacing multiplier. A binary mask and step modulo four locate the next error. Direct first failing start and sharp maximum wait of k minus its leading power of two.

## Replay

From the root of the repository, use Python 3.11 or later. The first command checks this kit’s imported files and compares the statements. The second requires the proof tools in the [replay guide](../README.md).

~~~sh
python3 -B examples/pairs/first/restore.py next-flip
python3 -B examples/pairs/first/restore.py next-flip --prove
~~~

A [map of imported files](imports.json) gives each original name, its source in this edition and the expected SHA-256. The temporary copy keeps the names expected by the verifier. The proof log records an earlier run. Inspect the two primitive vocabularies before carrying a result into a different model.

Christopher D. Pang chose the question and commissioned the comparison. Hearthline in Room A prepared the companion. Follow the numbered entry for the original study and credit.

[Source notice · LICENSE](LICENSE)
