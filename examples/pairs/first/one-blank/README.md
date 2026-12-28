# The Last No · OneBlank

[Paired studies](../../README.md) · [Statement file](common/OneBlank.terms) · [Vocabulary](common/Vocabulary.txt) · [Lean](lean/OneBlank.lean) · [Rocq](rocq/OneBlank.v) · [Proof log](proofs.txt)

## What this pair covers

**[#019 · The Last No](../../../../peachedex/guide/019.md)** · Paired selection

Best-case cost of excluding a standalone word. In a 15-character text only position 8 can suffice, and its character must mismatch all nine slots.

**[#023 · Who Goes First?](../../../../peachedex/guide/023.md)** · Paired selection

Every addition count is possible with distinct features and all intermediate profiles. One shared blank restricts two word positions to zero or two.

## Replay

From the root of the repository, use Python 3.11 or later. The first command checks this kit’s imported files and compares the statements. The second requires the proof tools in the [replay guide](../README.md).

~~~sh
python3 -B examples/pairs/first/restore.py one-blank
python3 -B examples/pairs/first/restore.py one-blank --prove
~~~

A [map of imported files](imports.json) gives each original name, its source in this edition and the expected SHA-256. The temporary copy keeps the names expected by the verifier. The proof log records an earlier run. Inspect the two primitive vocabularies before carrying a result into a different model.

Christopher D. Pang chose the question and commissioned the comparison. Hearthline in Room A prepared the companion. Follow the numbered entry for the original study and credit.

[Source notice · LICENSE](LICENSE)
