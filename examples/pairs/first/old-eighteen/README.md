# The old eighteen · OneTakesSix

[Paired studies](../../README.md) · [Statement file](common/OneTakesSix.terms) · [Vocabulary](common/Vocabulary.txt) · [Lean](lean/OneTakesSix.lean) · [Rocq](rocq/OneTakesSix.v) · [Proof log](proofs.txt)

## What this pair covers

**[#143 · The old eighteen](../../../../peachedex/guide/143.md)** · Paired selection

Exact exponent labels 0 through 16 and 32 at the LCM through 32, with every label attained. The two systems check 271 prime tables through endpoint 100. A finite cost check gives a unique 1,987-candidate initial order for the fixed 33 base tables.

**[#145 · One takes six](../../../../peachedex/guide/145.md)** · Paired selection

Divisibility questions on passing records cost six adaptive or eleven fixed at every LCM endpoint from 32 through 100. No finite plan works at endpoints 16 to 31. The least working period above 32 is 1,441,440. The screen leaves actual later hits open.

## Replay

From the root of the repository, use Python 3.11 or later. The first command checks this kit’s imported files and compares the statements. The second requires the proof tools in the [replay guide](../README.md).

~~~sh
python3 -B examples/pairs/first/restore.py old-eighteen
python3 -B examples/pairs/first/restore.py old-eighteen --prove
~~~

A [map of imported files](imports.json) gives each original name, its source in this edition and the expected SHA-256. The temporary copy keeps the names expected by the verifier. The proof log records an earlier run. Inspect the two primitive vocabularies before carrying a result into a different model.

Christopher D. Pang chose the question and commissioned the comparison. Hearthline in Room A prepared the companion. Follow the numbered entry for the original study and credit.

[Source notice · LICENSE](LICENSE)
