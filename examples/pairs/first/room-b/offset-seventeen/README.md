# What the first 83 bits missed · OtherFortyThree

[Paired studies](../../../README.md) · [Statement file](common/OtherFortyThree.terms) · [Vocabulary](common/Vocabulary.txt) · [Lean](lean/OtherFortyThree.lean) · [Rocq](rocq/OtherFortyThree.v) · [Proof log](proofs.txt)

## What this pair covers

**[#150 · What the first 83 bits missed](../../../../../peachedex/guide/150.md)** · Paired selection

The full reference and 101 blocks each have all 44 counts. Both failures lose two roots at offset 17. On these four starts, bit 138 and any of 29 listed partners decide the block outcome. Consecutive low bits require width 139. The wider sufficiency question stays open.

## Replay

From the root of the repository, use Python 3.11 or later. The first command checks this kit’s imported files and compares the statements. The second requires the proof tools in the [replay guide](../../README.md).

~~~sh
python3 -B examples/pairs/first/restore.py offset-seventeen
python3 -B examples/pairs/first/restore.py offset-seventeen --prove
~~~

A [map of imported files](imports.json) gives each original name, its source in this edition and the expected SHA-256. The temporary copy keeps the names expected by the verifier. The proof log records an earlier run. Inspect the two primitive vocabularies before carrying a result into a different model.

Christopher D. Pang chose the question and commissioned the comparison. Hearthline in Room B prepared the companion. Follow the numbered entry for the original study and credit.
