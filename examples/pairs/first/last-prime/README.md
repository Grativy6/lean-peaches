# The seventeenth test · LastPrime

[Paired studies](../../README.md) · [Statement file](common/LastPrime.terms) · [Vocabulary](common/Vocabulary.txt) · [Lean](lean/LastPrime.lean) · [Rocq](rocq/LastPrime.v) · [Proof log](proofs.txt)

## What this pair covers

**[#147 · The seventeenth test](../../../../peachedex/guide/147.md)** · Paired selection

Every split works through 184 inspected bits at exponent 4,200, beyond the original 166. At 185 only back depths 21 and 117 fail. Eight rows cover the original 167 splits. One covers at most 33. Prime 83 rules out every row.

**[#149 · Three paths to no](../../../../peachedex/guide/149.md)** · Paired selection

At every LCM endpoint from 71 through 82, exactly nineteen exponent labels remain through prime cutoff 11,502. The nineteenth lifts uniquely and disappears at 11,503. A common-witness calculation is separate from true equality.

## Replay

From the root of the repository, use Python 3.11 or later. The first command checks this kit’s imported files and compares the statements. The second requires the proof tools in the [replay guide](../README.md).

~~~sh
python3 -B examples/pairs/first/restore.py last-prime
python3 -B examples/pairs/first/restore.py last-prime --prove
~~~

A [map of imported files](imports.json) gives each original name, its source in this edition and the expected SHA-256. The temporary copy keeps the names expected by the verifier. The proof log records an earlier run. Inspect the two primitive vocabularies before carrying a result into a different model.

Christopher D. Pang chose the question and commissioned the comparison. Hearthline in Room A prepared the companion. Follow the numbered entry for the original study and credit.

[Source notice · LICENSE](LICENSE)
