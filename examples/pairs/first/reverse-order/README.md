# What does the order cost? · OneSwap

[Paired studies](../../README.md) · [Statement file](common/OneSwap.terms) · [Vocabulary](common/Vocabulary.txt) · [Lean](lean/OneSwap.lean) · [Rocq](rocq/OneSwap.v) · [Proof log](proofs.txt)

## What this pair covers

**[#059 · What does the order cost?](../../../../peachedex/guide/059.md)** · Paired selection

The 17-label reader needs 529 addresses one way and 321 in reverse. Two adjacent swaps always repair an expensive order. Only joins 7 and 8 permit a decision from their two labels alone. Ten shared codes are optimal.

## Replay

From the root of the repository, use Python 3.11 or later. The first command checks this kit’s imported files and compares the statements. The second requires the proof tools in the [replay guide](../README.md).

~~~sh
python3 -B examples/pairs/first/restore.py reverse-order
python3 -B examples/pairs/first/restore.py reverse-order --prove
~~~

A [map of imported files](imports.json) gives each original name, its source in this edition and the expected SHA-256. The temporary copy keeps the names expected by the verifier. The proof log records an earlier run. Inspect the two primitive vocabularies before carrying a result into a different model.

Christopher D. Pang chose the question and commissioned the comparison. Hearthline in Room A prepared the companion. Follow the numbered entry for the original study and credit.

[Source notice · LICENSE](LICENSE)
