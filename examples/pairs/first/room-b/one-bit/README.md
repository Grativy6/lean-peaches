# Move one bit · OneBitMore

[Paired studies](../../../README.md) · [Statement file](common/OneBitMore.terms) · [Vocabulary](common/Vocabulary.txt) · [Lean](lean/OneBitMore.lean) · [Rocq](rocq/OneBitMore.v) · [Proof log](proofs.txt)

## What this pair covers

**[#100 · Move one bit](../../../../../peachedex/guide/100.md)** · Paired selection

The original six high/low splits. The first compatible row and exact high limit at each low depth, plus every one-digit return among the six for any budget.

## Replay

From the root of the repository, use Python 3.11 or later. The first command checks this kit’s imported files and compares the statements. The second requires the proof tools in the [replay guide](../../README.md).

~~~sh
python3 -B examples/pairs/first/restore.py one-bit
python3 -B examples/pairs/first/restore.py one-bit --prove
~~~

A [map of imported files](imports.json) gives each original name, its source in this edition and the expected SHA-256. The temporary copy keeps the names expected by the verifier. The proof log records an earlier run. Inspect the two primitive vocabularies before carrying a result into a different model.

Christopher D. Pang chose the question and commissioned the comparison. Hearthline in Room B prepared the companion. Follow the numbered entry for the original study and credit.
