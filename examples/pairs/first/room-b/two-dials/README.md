# What gives away Seventeen? · TwoDials

[Paired studies](../../../README.md) · [Statement file](common/TwoDials.terms) · [Vocabulary](common/Vocabulary.txt) · [Lean](lean/TwoDials.lean) · [Rocq](rocq/TwoDials.v) · [Proof log](proofs.txt)

## What this pair covers

**[#074 · What gives away Seventeen?](../../../../../peachedex/guide/074.md)** · Paired selection

Exact extra widths for the 7 and 11 frame for all upper bounds. Includes distinct packets at 2 versus 9 and 17 versus 38 versus 39.

## Replay

From the root of the repository, use Python 3.11 or later. The first command checks this kit’s imported files and compares the statements. The second requires the proof tools in the [replay guide](../../README.md).

~~~sh
python3 -B examples/pairs/first/restore.py two-dials
python3 -B examples/pairs/first/restore.py two-dials --prove
~~~

A [map of imported files](imports.json) gives each original name, its source in this edition and the expected SHA-256. The temporary copy keeps the names expected by the verifier. The proof log records an earlier run. Inspect the two primitive vocabularies before carrying a result into a different model.

Christopher D. Pang chose the question and commissioned the comparison. Hearthline in Room B prepared the companion. Follow the numbered entry for the original study and credit.
