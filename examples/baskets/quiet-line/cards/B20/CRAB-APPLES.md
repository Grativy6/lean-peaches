# B20 · Paint the receipts

[Editable card](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Studio](../../index.html) · [Proofs](../../../color-the-receipts/MAP.md) · [Record](../../results/rows20.json)
[Original executable check](../../../color-the-receipts/compare.py) · [Original proof and program replay](../../results/original20.txt)


## Do colors and grants count the same policies?

Six aggregate queries, for zero to five receipts. Includes the full 395,094-policy count at five.

| Reader | Method |
|---|---|
| [Python](../../compare.py) | Enumerate pinned three-colorings. Recover grants and build the histogram of the final A amount. |
| [Rust](../../../color-the-receipts/rust/colors.rs) | The B19 reader enumerates grant increments. A separate Rust counter enumerates even-corner colors. |

**Shared inputs** · The desks program is identical to B19. Both formulations use the same indexed cube and fixed root.

**Match** · 6 rows · 6 distinct requests. Two builds · both orders · one changed reply located.

The primary digest covers six histogram requests. The second Rust reader has no request stream and is checked on the six totals in its native order. The formal correspondence is separate.

Row 4 checks `count 3`. Changing this response in memory must identify that row. [Expected response](../../results/rows20.json).

**Boundary** · The six histograms and six totals do not compare a serialized list of every individual coloring.

Look for PolicyLaw in the Paint study. From the quiet-line folder, use the command below.

`python3 -B compare.py 20   ·   results/rows20.json`

SHA-256 of compact ASCII JSON pairs, each request and checked answer followed by LF. Reversed input runs restore the original order. A digest binds these rows only.

`d7ed420ff44bb07d3337585149b77e7593b313a1a6996ba1580717232c127aa8`
