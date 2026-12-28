# B22 · Can you leave out just one?

[Editable card](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Studio](../../index.html) · [Proofs](../../../below-the-roof/MAP.md) · [Record](../../results/rows22.json)
[Original executable check](../../../below-the-roof/check.py) · [Original proof and program replay](../../results/original22.txt)


## Where does the second-largest minimum land?

All 396,131 policies through five receipts, 104 sharp examples through nine receipts and six invalid rows.

| Reader | Method |
|---|---|
| [Python](../../compare.py) | Test single changes by membership in the complete policy set. Rebuild all opposite corners of a mixed square. |
| [Rust](../../../below-the-roof/rust/roof.rs) | Compute signed height differences, count strict extrema and return square witnesses for omitted rows. |

**Shared inputs** · The Python input population comes from the earlier cube generator. Both use the least omitted nonempty row.

**Match** · 396,241 rows · 396,205 distinct requests. Two builds · both orders · one changed reply located.

Both Rust builds see all five-receipt policies. Every valid answer matches the exact essential count and the ordered witness. At five receipts the largest two minima are 31 and 27.

Row 571 checks `0101011101111112`. Changing this response in memory must identify that row. [Expected response](../../results/rows22.json).

**Boundary** · Additional six- to nine-receipt examples are selected. Their local edits are checked by edge tests.

Look for GapLaw in the Roof study. From the quiet-line folder, use the command below.

`python3 -B compare.py 22   ·   results/rows22.json`

SHA-256 of compact ASCII JSON pairs, each request and checked answer followed by LF. Reversed input runs restore the original order. A digest binds these rows only.

`49be6fdce61d5ac50571c7744f093e073493fb46bcc44816298d42ab97a44797`
