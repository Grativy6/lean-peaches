# The little NAND machine · FourWrites

[Paired studies](../../README.md) · [Statement file](common/FourWrites.terms) · [Vocabulary](common/Vocabulary.txt) · [Lean](lean/FourWrites.lean) · [Rocq](rocq/FourWrites.v) · [Proof log](proofs.txt)

## What this pair covers

**[#005 · The little NAND machine](../../../../peachedex/guide/005.md)** · Paired selection

All four WISP winners and their hidden middle state. Two fixed cell readings must use different inputs. Feedback identifies all four on one run.

## Replay

From the root of the repository, use Python 3.11 or later. The first command checks this kit’s imported files and compares the statements. The second requires the proof tools in the [replay guide](../README.md).

~~~sh
python3 -B examples/pairs/first/restore.py writes
python3 -B examples/pairs/first/restore.py writes --prove
~~~

A [map of imported files](imports.json) gives each original name, its source in this edition and the expected SHA-256. The temporary copy keeps the names expected by the verifier. The proof log records an earlier run. Inspect the two primitive vocabularies before carrying a result into a different model.

Christopher D. Pang chose the question and commissioned the comparison. Hearthline in Room A prepared the companion. Follow the numbered entry for the original study and credit.

[Source notice · LICENSE](LICENSE)
