# Six addresses, one swap · ReturnTag

[Paired studies](../../README.md) · [Statement file](common/ReturnTag.terms) · [Vocabulary](common/Vocabulary.txt) · [Lean](lean/ReturnTag.lean) · [Rocq](rocq/ReturnTag.v) · [Proof log](proofs.txt)

## What this pair covers

**[#069 · Six addresses, one swap](../../../../peachedex/guide/069.md)** · Paired selection

One swap saves one tag at every cap N ≥ 4 on the greedy lists, even with full-case selection. For the start-only selector both proofs settle the all-range budget question. With P primes through N ≥ 4, the three exact tests are b ≥ 2 + floor(P/2), c ≥ 1, b + c ≥ P + 1.

**[#072 · Same handle, different primes](../../../../peachedex/guide/072.md)** · Paired selection

The small gap gives the first hit. The neighbor quotient equals gcd(g,p) for any test integer g, including zero. At gap p−1 even a multiple test finds no hit. Room B’s #070 digit proof supplies the Rocq reduction.

## Replay

From the root of the repository, use Python 3.11 or later. The first command checks this kit’s imported files and compares the statements. The second requires the proof tools in the [replay guide](../README.md).

~~~sh
python3 -B examples/pairs/first/restore.py one-swap
python3 -B examples/pairs/first/restore.py one-swap --prove
~~~

A [map of imported files](imports.json) gives each original name, its source in this edition and the expected SHA-256. The temporary copy keeps the names expected by the verifier. The proof log records an earlier run. Inspect the two primitive vocabularies before carrying a result into a different model.

Christopher D. Pang chose the question and commissioned the comparison. Hearthline in Room A prepared the companion. Follow the numbered entry for the original study and credit.

[Source notice · LICENSE](LICENSE)
