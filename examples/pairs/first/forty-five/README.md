# The missing pair · FortyFive

[Paired studies](../../README.md) · [Statement file](common/FortyFive.terms) · [Vocabulary](common/Vocabulary.txt) · [Lean](lean/FortyFive.lean) · [Rocq](rocq/FortyFive.v) · [Proof log](proofs.txt)

## What this pair covers

**[#107 · The missing pair](../../../../peachedex/guide/107.md)** · Paired selection

The complete set of winning rows contains 93 and has at most 45 members. Lean supplies the finite sheet and polynomial evaluations used in Rocq. Both derive separation, the sharp rate 38.05 and the 13-bit price for the 99 short misses. Earlier false alarms preserved.

## Replay

From the root of the repository, use Python 3.11 or later. The first command checks this kit’s imported files and compares the statements. The second requires the proof tools in the [replay guide](../README.md).

~~~sh
python3 -B examples/pairs/first/restore.py forty-five
python3 -B examples/pairs/first/restore.py forty-five --prove
~~~

A [map of imported files](imports.json) gives each original name, its source in this edition and the expected SHA-256. The temporary copy keeps the names expected by the verifier. The proof log records an earlier run. Inspect the two primitive vocabularies before carrying a result into a different model.

Christopher D. Pang chose the question and commissioned the comparison. Hearthline in Room A prepared the companion. Follow the numbered entry for the original study and credit.

[Source notice · LICENSE](LICENSE)
