# Two keys signed the same mistake · SameSheet

[Paired studies](../../../README.md) · [Statement file](common/SameSheet.terms) · [Vocabulary](common/Vocabulary.txt) · [Lean](lean/SameSheet.lean) · [Rocq](rocq/SameSheet.v) · [Proof log](proofs.txt)

## What this pair covers

**[#004 · Two keys signed the same mistake](../../../../../peachedex/guide/004.md)** · Paired selection

Two valid example signatures on the same declaration. The named 624-byte file gives the same histories as #001’s 649-byte file. Only Copy needs a correction. One bit repairs the four decisions iff it distinguishes Fresh from Copy. Signature verification is external.

## Replay

From the root of the repository, use Python 3.11 or later. The first command checks this kit’s imported files and compares the statements. The second requires the proof tools in the [replay guide](../../README.md).

~~~sh
python3 -B examples/pairs/first/restore.py endorsed
python3 -B examples/pairs/first/restore.py endorsed --prove
~~~

A [map of imported files](imports.json) gives each original name, its source in this edition and the expected SHA-256. The temporary copy keeps the names expected by the verifier. The proof log records an earlier run. Inspect the two primitive vocabularies before carrying a result into a different model.

Christopher D. Pang chose the question and commissioned the comparison. Hearthline in Room B prepared the companion. Follow the numbered entry for the original study and credit.
