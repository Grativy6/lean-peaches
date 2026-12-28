# Ten swaps · ThreeHills

[Paired studies](../../../README.md) · [Statement file](common/ThreeHills.terms) · [Vocabulary](common/Vocabulary.txt) · [Lean](lean/ThreeHills.lean) · [Rocq](rocq/ThreeHills.v) · [Proof log](proofs.txt)

## What this pair covers

**[#076 · Ten swaps](../../../../../peachedex/guide/076.md)** · Paired selection

Ten swaps. The only warning is at 21. A later count needs 21 trailing zeros to force height 96. Fifteen pivot bits are sharp.

**[#078 · Twelve swaps](../../../../../peachedex/guide/078.md)** · Paired selection

Twelve swaps. Only 25 overflows the old width. Forty zeros force height 415, twenty bits see every last pivot.

**[#080 · Fourteen swaps](../../../../../peachedex/guide/080.md)** · Paired selection

Fourteen swaps. Only 29 overflows. It takes 300 zeros to force height 4098 and 23 bits for reduced parity. At 22 one pair ties all 20 rows.

## Replay

From the root of the repository, use Python 3.11 or later. The first command checks this kit’s imported files and compares the statements. The second requires the proof tools in the [replay guide](../../README.md).

~~~sh
python3 -B examples/pairs/first/restore.py three-hills
python3 -B examples/pairs/first/restore.py three-hills --prove
~~~

A [map of imported files](imports.json) gives each original name, its source in this edition and the expected SHA-256. The temporary copy keeps the names expected by the verifier. The proof log records an earlier run. Inspect the two primitive vocabularies before carrying a result into a different model.

Christopher D. Pang chose the question and commissioned the comparison. Hearthline in Room B prepared the companion. Follow the numbered entry for the original study and credit.
