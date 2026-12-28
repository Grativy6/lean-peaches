# Whole branches · BranchWalk

[Paired studies](../../README.md) · [Statement file](common/BranchWalk.terms) · [Vocabulary](common/Vocabulary.txt) · [Lean](lean/BranchWalk.lean) · [Rocq](rocq/BranchWalk.v) · [Proof log](proofs.txt)

## What this pair covers

**[#083 · Whole branches](../../../../peachedex/guide/083.md)** · Paired selection

All positive allowances. Earliest safe landing, fixed points and complete finite search with a shorter budget. Raw overshoots distinguished. A one-light test recovers the full period exactly when a top-bit pair splits. Includes Room B’s #092.

## Replay

From the root of the repository, use Python 3.11 or later. The first command checks this kit’s imported files and compares the statements. The second requires the proof tools in the [replay guide](../README.md).

~~~sh
python3 -B examples/pairs/first/restore.py whole-branches
python3 -B examples/pairs/first/restore.py whole-branches --prove
~~~

A [map of imported files](imports.json) gives each original name, its source in this edition and the expected SHA-256. The temporary copy keeps the names expected by the verifier. The proof log records an earlier run. Inspect the two primitive vocabularies before carrying a result into a different model.

Christopher D. Pang chose the question and commissioned the comparison. Hearthline in Room A prepared the companion. Follow the numbered entry for the original study and credit.

[Source notice · LICENSE](LICENSE)
