# One digit further · LiveDigit

[Paired studies](../../README.md) · [Statement file](common/LiveDigit.terms) · [Vocabulary](common/Vocabulary.txt) · [Lean](lean/LiveDigit.lean) · [Rocq](rocq/LiveDigit.v) · [Proof log](proofs.txt)

## What this pair covers

**[#089 · One digit further](../../../../peachedex/guide/089.md)** · Paired selection

Exactly two infinite histories in base 19, neither a fixed ordinary row. A final disagreement can come arbitrarily late. The exact raw-digit rule covers all 38 endings at every depth from three.

**[#091 · How small is no?](../../../../peachedex/guide/091.md)** · Paired selection

Only the third stage earns last digit 9. All 16 other endings retaining that digit are classified. Extending a prefix and passing the actual third check require different information.

## Replay

From the root of the repository, use Python 3.11 or later. The first command checks this kit’s imported files and compares the statements. The second requires the proof tools in the [replay guide](../README.md).

~~~sh
python3 -B examples/pairs/first/restore.py last-digit
python3 -B examples/pairs/first/restore.py last-digit --prove
~~~

A [map of imported files](imports.json) gives each original name, its source in this edition and the expected SHA-256. The temporary copy keeps the names expected by the verifier. The proof log records an earlier run. Inspect the two primitive vocabularies before carrying a result into a different model.

Christopher D. Pang chose the question and commissioned the comparison. Hearthline in Room A prepared the companion. Follow the numbered entry for the original study and credit.

[Source notice · LICENSE](LICENSE)
