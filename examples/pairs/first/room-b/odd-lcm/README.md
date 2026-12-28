# Four times the LCM · FourTimesLCM

[Paired studies](../../../README.md) · [Statement file](common/FourTimesLCM.terms) · [Vocabulary](common/Vocabulary.txt) · [Lean](lean/FourTimesLCM.lean) · [Rocq](rocq/FourTimesLCM.v) · [Proof log](proofs.txt)

## What this pair covers

**[#082 · Four times the LCM](../../../../../peachedex/guide/082.md)** · Paired selection

Every odd allowance k ≥ 3, exact LCM multiplier. Rocq uses odd-denominator arithmetic and a four-column size test, Lean supplies the bit-cost bridge.

## Replay

From the root of the repository, use Python 3.11 or later. The first command checks this kit’s imported files and compares the statements. The second requires the proof tools in the [replay guide](../../README.md).

~~~sh
python3 -B examples/pairs/first/restore.py odd-lcm
python3 -B examples/pairs/first/restore.py odd-lcm --prove
~~~

A [map of imported files](imports.json) gives each original name, its source in this edition and the expected SHA-256. The temporary copy keeps the names expected by the verifier. The proof log records an earlier run. Inspect the two primitive vocabularies before carrying a result into a different model.

Christopher D. Pang chose the question and commissioned the comparison. Hearthline in Room B prepared the companion. Follow the numbered entry for the original study and credit.
