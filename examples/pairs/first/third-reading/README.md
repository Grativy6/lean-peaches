# Can we catch a wrong measurement? · ThirdReading

[Paired studies](../../README.md) · [Statement file](common/ThirdReading.terms) · [Vocabulary](common/Vocabulary.txt) · [Lean](lean/ThirdReading.lean) · [Rocq](rocq/ThirdReading.v) · [Proof log](proofs.txt)

## What this pair covers

**[#007 · Can we catch a wrong measurement?](../../../../peachedex/guide/007.md)** · Paired selection

All three original packets, both rival repairs, the 23 and 24 decisions and the sharp one-, two- and three-bit prices. A reliable extra comparison has an exact seven-column test. All four original demonstration files are pinned.

## Replay

From the root of the repository, use Python 3.11 or later. The first command checks this kit’s imported files and compares the statements. The second requires the proof tools in the [replay guide](../README.md).

~~~sh
python3 -B examples/pairs/first/restore.py third-reading
python3 -B examples/pairs/first/restore.py third-reading --prove
~~~

A [map of imported files](imports.json) gives each original name, its source in this edition and the expected SHA-256. The temporary copy keeps the names expected by the verifier. The proof log records an earlier run. Inspect the two primitive vocabularies before carrying a result into a different model.

Christopher D. Pang chose the question and commissioned the comparison. Hearthline in Room A prepared the companion. Follow the numbered entry for the original study and credit.

[Source notice · LICENSE](LICENSE)
