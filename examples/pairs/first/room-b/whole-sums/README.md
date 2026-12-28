# Which shifts copy a whole pattern? · WholeSums

[Paired studies](../../../README.md) · [Statement file](common/WholeSums.terms) · [Vocabulary](common/Vocabulary.txt) · [Lean](lean/WholeSums.lean) · [Rocq](rocq/WholeSums.v) · [Proof log](proofs.txt)

## What this pair covers

**[#011 · Which shifts copy a whole pattern?](../../../../../peachedex/guide/011.md)** · Paired selection

A single thick set of positions works for every finite selection of powers. Uniform density over sliding windows and a real four-switch failure at 46. Rocq uses the multiplier input, Lean derives it.

## Replay

From the root of the repository, use Python 3.11 or later. The first command checks this kit’s imported files and compares the statements. The second requires the proof tools in the [replay guide](../../README.md).

~~~sh
python3 -B examples/pairs/first/restore.py whole-sums
python3 -B examples/pairs/first/restore.py whole-sums --prove
~~~

A [map of imported files](imports.json) gives each original name, its source in this edition and the expected SHA-256. The temporary copy keeps the names expected by the verifier. The proof log records an earlier run. Inspect the two primitive vocabularies before carrying a result into a different model.

Christopher D. Pang chose the question and commissioned the comparison. Hearthline in Room B prepared the companion. Follow the numbered entry for the original study and credit.
