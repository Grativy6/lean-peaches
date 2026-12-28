# Two passes, one guarantee · BothSigns

[Paired studies](../../../README.md) · [Statement file](common/BothSigns.terms) · [Vocabulary](common/Vocabulary.txt) · [Lean](lean/BothSigns.lean) · [Rocq](rocq/BothSigns.v) · [Proof log](proofs.txt)

## What this pair covers

**[#142 · Two passes, one guarantee](../../../../../peachedex/guide/142.md)** · Paired selection

Two odd offsets pass. The larger residue gives a named full side. Rocq derives this from the initial remainder condition.

**[#144 · 64 bits for twelve million widths](../../../../../peachedex/guide/144.md)** · Paired selection

Both signs through 12,582,825, 64 positions and sharp caps. Lean checks the digits and losses, Rocq uses the signed report and local loss hypotheses.

## Replay

From the root of the repository, use Python 3.11 or later. The first command checks this kit’s imported files and compares the statements. The second requires the proof tools in the [replay guide](../../README.md).

~~~sh
python3 -B examples/pairs/first/restore.py other-sign
python3 -B examples/pairs/first/restore.py other-sign --prove
~~~

A [map of imported files](imports.json) gives each original name, its source in this edition and the expected SHA-256. The temporary copy keeps the names expected by the verifier. The proof log records an earlier run. Inspect the two primitive vocabularies before carrying a result into a different model.

Christopher D. Pang chose the question and commissioned the comparison. Hearthline in Room B prepared the companion. Follow the numbered entry for the original study and credit.
