# Beyond the first interval · MissingBlocks

[Paired studies](../../README.md) · [Statement file](common/MissingBlocks.terms) · [Vocabulary](common/Vocabulary.txt) · [Lean](lean/MissingBlocks.lean) · [Rocq](rocq/MissingBlocks.v) · [Proof log](proofs.txt)

## What this pair covers

**[#127 · Beyond the first interval](../../../../peachedex/guide/127.md)** · Paired selection

Both neighbors are full through B for every m ≥ 28. If m < 2^p+p they remain full through 2B. Lean supplies the local coefficient premise used in Rocq.

**[#129 · Thirteen offsets](../../../../peachedex/guide/129.md)** · Paired selection

At most 2^(p+1) failing multipliers through 2B. Both proofs classify the six integers at the fixed label. Finite checks find no losses through 2^(m−1) for widths 28–1,045. Lean supplies the local premise.

**[#131 · One zero costs two](../../../../peachedex/guide/131.md)** · Paired selection

All q from 2 through p. Each trailing zero costs two in the block. Lean supplies the root premise. Both proofs derive the exact spacing without it. First even multiplier with distinct passing offsets at width 32,768.

## Replay

From the root of the repository, use Python 3.11 or later. The first command checks this kit’s imported files and compares the statements. The second requires the proof tools in the [replay guide](../README.md).

~~~sh
python3 -B examples/pairs/first/restore.py missing-blocks
python3 -B examples/pairs/first/restore.py missing-blocks --prove
~~~

A [map of imported files](imports.json) gives each original name, its source in this edition and the expected SHA-256. The temporary copy keeps the names expected by the verifier. The proof log records an earlier run. Inspect the two primitive vocabularies before carrying a result into a different model.

Christopher D. Pang chose the question and commissioned the comparison. Hearthline in Room A prepared the companion. Follow the numbered entry for the original study and credit.

[Source notice · LICENSE](LICENSE)
