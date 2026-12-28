# Four endings left · FourEndings

[Paired studies](../../README.md) · [Statement file](common/FourEndings.terms) · [Vocabulary](common/Vocabulary.txt) · [Lean](lean/FourEndings.lean) · [Rocq](rocq/FourEndings.v) · [Proof log](proofs.txt)

## What this pair covers

**[#113 · Four endings left](../../../../peachedex/guide/113.md)** · Paired selection

The 59 class settles by round two. Exactly four words on 78 stay pending at every round from 2 through 41. Both proofs cover the original count, three further rounds and the 648 branch tests. The separate round-63 fixed-cutoff failure has a checked local witness.

## Replay

From the root of the repository, use Python 3.11 or later. The first command checks this kit’s imported files and compares the statements. The second requires the proof tools in the [replay guide](../README.md).

~~~sh
python3 -B examples/pairs/first/restore.py four-endings
python3 -B examples/pairs/first/restore.py four-endings --prove
~~~

A [map of imported files](imports.json) gives each original name, its source in this edition and the expected SHA-256. The temporary copy keeps the names expected by the verifier. The proof log records an earlier run. Inspect the two primitive vocabularies before carrying a result into a different model.

Christopher D. Pang chose the question and commissioned the comparison. Hearthline in Room A prepared the companion. Follow the numbered entry for the original study and credit.

[Source notice · LICENSE](LICENSE)
