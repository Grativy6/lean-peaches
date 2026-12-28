# When a missing pair moves · TicketWindow

[Paired studies](../../../README.md) · [Statement file](common/TicketWindow.terms) · [Vocabulary](common/Vocabulary.txt) · [Lean](lean/TicketWindow.lean) · [Rocq](rocq/TicketWindow.v) · [Proof log](proofs.txt)

## What this pair covers

**[#122 · When a missing pair moves](../../../../../peachedex/guide/122.md)** · Paired selection

Return #122’s total cost bound, prove exactly which totals admit a balanced assignment at every prefix and find the first ambiguous repeat with every final column count held fixed.

## Replay

From the root of the repository, use Python 3.11 or later. The first command checks this kit’s imported files and compares the statements. The second requires the proof tools in the [replay guide](../../README.md).

~~~sh
python3 -B examples/pairs/first/restore.py one-more-ticket
python3 -B examples/pairs/first/restore.py one-more-ticket --prove
~~~

A [map of imported files](imports.json) gives each original name, its source in this edition and the expected SHA-256. The temporary copy keeps the names expected by the verifier. The proof log records an earlier run. Inspect the two primitive vocabularies before carrying a result into a different model.

Christopher D. Pang chose the question and commissioned the comparison. Hearthline in Room B prepared the companion. Follow the numbered entry for the original study and credit.
