# B22 companion · One step away

[Edit](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Desk](../../index.html) · [Proof map](../../MAP.md) · [Record](../../results/rows22.json)

## Can 15 rows cover every receipt set within one step?

Seven flags. Empty is free. A floor-half grant, with and without one transmitted row. Separate tests cover whole parcel losses.

| Reader | Method |
|---|---|
| [Python](../../bench.py) | Fill the first unclaimed view with a disjoint ball. Compute each query from its nearest surviving label. |
| [Rust](../../layouts.rs) | Permute seven nonzero vectors. Rebuild lines by vector addition. A second program bounds grants directly. |

**Shared inputs** · The row encoding, unit cost per changed flag and fixed implicit empty row. The grant reader comes from The quiet line.

**Match** · 61,440 queries · 30 layouts · 240 layer lists. Two builds · queries in both orders · changed reply located.

Each missing row opens eight views. Seven cost two units, one costs three. Moving a parcel divider once can expose all eight.

Changing reply 136 in memory must identify its position. The original answer is `ok 0 3 3 6 0 0 3`.

**Boundary** · The searches agree on the 30 labelled layouts. No formal enumeration of those 30. Shared failures can erase both copies.

Find OneLossLaw in [Spare](../../Spare.terms)

[Grant reader](../../../quiet-line/reader.rs) · [Separate boundary tests](../../results/boundary.json) · [Formal replay](../../results/proof.txt)

From the one-step-away folder, run `python3 -B bench.py`.

SHA-256 covers compact ASCII JSON pairs with LF, request then answer, in the original order. The 240 layout and layer pairs come first. The layout process has no query input.

`d165b38d452cb3f655c043677ad604b8e1c3db4a21e8cd8374009cdbf265a95a`
