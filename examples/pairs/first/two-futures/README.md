# Where the clocks forget · BothWays

[Paired studies](../../README.md) · [Statement file](common/BothWays.terms) · [Vocabulary](common/Vocabulary.txt) · [Lean](lean/BothWays.lean) · [Rocq](rocq/BothWays.v) · [Proof log](proofs.txt)

## What this pair covers

**[#049 · Where the clocks forget](../../../../peachedex/guide/049.md)** · Paired selection

The exact minima 42 and 23,376. Either way two minimizing allocations can share only the two extreme pasts. Lean translates the original full trees both ways. Rocq checks the finite allocation problem.

## Replay

From the root of the repository, use Python 3.11 or later. The first command checks this kit’s imported files and compares the statements. The second requires the proof tools in the [replay guide](../README.md).

~~~sh
python3 -B examples/pairs/first/restore.py two-futures
python3 -B examples/pairs/first/restore.py two-futures --prove
~~~

A [map of imported files](imports.json) gives each original name, its source in this edition and the expected SHA-256. The temporary copy keeps the names expected by the verifier. The proof log records an earlier run. Inspect the two primitive vocabularies before carrying a result into a different model.

Christopher D. Pang chose the question and commissioned the comparison. Hearthline in Room A prepared the companion. Follow the numbered entry for the original study and credit.

[Source notice · LICENSE](LICENSE)
