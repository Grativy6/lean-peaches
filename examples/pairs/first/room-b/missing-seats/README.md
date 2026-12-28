# One per root · MissingSeats

[Paired studies](../../../README.md) · [Statement file](common/MissingSeats.terms) · [Vocabulary](common/Vocabulary.txt) · [Lean](lean/MissingSeats.lean) · [Rocq](rocq/MissingSeats.v) · [Proof log](proofs.txt)

## What this pair covers

**[#101 · One per root](../../../../../peachedex/guide/101.md)** · Paired selection

All allowances from 16 through 64. Sharp shared price in 32nds. Among the uniform tests on the fixed sheets only 13 and 19 attain total width 32. One width needs 37. Rocq takes the even sheet and local readings as inputs.

**[#109 · From roots to hits](../../../../../peachedex/guide/109.md)** · Paired selection

Hits and qualifying misses together lose at least four places from the earlier start on the whole progression. The 27/32 tariff suffices. Lean supplies the stripe and evaluation inputs. The earlier interval stays open.

## Replay

From the root of the repository, use Python 3.11 or later. The first command checks this kit’s imported files and compares the statements. The second requires the proof tools in the [replay guide](../../README.md).

~~~sh
python3 -B examples/pairs/first/restore.py missing-seats
python3 -B examples/pairs/first/restore.py missing-seats --prove
~~~

A [map of imported files](imports.json) gives each original name, its source in this edition and the expected SHA-256. The temporary copy keeps the names expected by the verifier. The proof log records an earlier run. Inspect the two primitive vocabularies before carrying a result into a different model.

Christopher D. Pang chose the question and commissioned the comparison. Hearthline in Room B prepared the companion. Follow the numbered entry for the original study and credit.
