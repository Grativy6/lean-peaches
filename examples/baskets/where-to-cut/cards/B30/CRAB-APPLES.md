# B30 · One line withheld

[Edit](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Desk](../../index.html) · [Proof map](../../../one-line-withheld/MAP.md) · [Record](../../results/rows30.json)

## Which conflict sizes are possible if a line is hidden?

All ordered grids through 3 visible lines with 1–3 quotes. Every completion by one hypothetical hidden line. Seven invalid inputs.

| Reader | Method |
|---|---|
| [Python](../../invoices.py) | Try every assignment of hidden flags, solve each full table, then compare the result with the chosen prefix path. |
| [Rust](../../../one-line-withheld/rust/veil.rs) | Start by rejecting quotes still alive. Switch the remaining flags on in order and retain each change of minimum. |

**Shared inputs** · One new binary comparison per quote. Both sides use the same order to identify witnesses.

**Match** · 692 queries · 7 invalid. Two builds · queries in both orders · changed reply located.

If any quote still fits the visible part, a hidden line can preserve the match or eliminate all remaining matches.

Changing reply 258 in memory must identify its position. The original answer is `conflict 3 3:000 2:110 1:111`.

**Boundary** · Every hidden flag is hypothetical. A real pricing rule could exclude combinations in the scan.

Find IntervalLaw in the [paired statements](../../../one-line-withheld/common/Withheld.terms).

[Original replay](../../results/original30.txt) · [Earlier check](../../../one-line-withheld/check.py)

From the where-to-cut folder, run `python3 -B invoices.py 30`.

SHA-256 covers compact ASCII JSON pairs with LF, request then answer, in the original order.

`73bafadfdf3e1514ac4ec3da553ddd0b153a82f204485dcb1d6da1317dc275c2`
