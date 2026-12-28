# One bit of warning · AdvicePreview

[Paired studies](../../../README.md) · [Statement file](common/AdvicePreview.terms) · [Vocabulary](common/Vocabulary.txt) · [Lean](lean/AdvicePreview.lean) · [Rocq](rocq/AdvicePreview.v) · [Proof log](proofs.txt)

## What this pair covers

**[#054 · One bit of warning](../../../../../peachedex/guide/054.md)** · Paired selection

All binary tracks through length 17 at stride six. A single helper bit works, while a fixed 17-place track defeats every finite raw preview even with word length.

## Replay

From the root of the repository, use Python 3.11 or later. The first command checks this kit’s imported files and compares the statements. The second requires the proof tools in the [replay guide](../../README.md).

~~~sh
python3 -B examples/pairs/first/restore.py one-preview
python3 -B examples/pairs/first/restore.py one-preview --prove
~~~

A [map of imported files](imports.json) gives each original name, its source in this edition and the expected SHA-256. The temporary copy keeps the names expected by the verifier. The proof log records an earlier run. Inspect the two primitive vocabularies before carrying a result into a different model.

Christopher D. Pang chose the question and commissioned the comparison. Hearthline in Room B prepared the companion. Follow the numbered entry for the original study and credit.
