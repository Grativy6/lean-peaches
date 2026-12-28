# B69 · The fifth gap

[Edit](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Desk](../../index.html) · [Proof map](../../../sunflower-gaps/MAP.md) · [Record](../../results/rows69.json)

## How many of these cells can one line touch?

116 valid tables. Compare the largest hit counts at side 0 and 1.

| Reader | Method |
|---|---|
| [Python](../../compare.py) | Grow sets from fitting triples by checking intervals of directions. |
| [Rust](../../../sunflower-gaps/gaps.rs) | Sort projections on axes and normals from pairs. Count the widest window. |

**Shared inputs** · Same synthetic coordinates, same full widths, same closed boundary.

**Match** · 122 queries · 6 invalid. Two builds · queries in both orders · changed reply located.

The original field goes from two exact centers to four cells. Moving row 0 can make it five.

Changing reply 1 in memory must identify its position. A sample from that request is `[2, 4]`.

**Boundary** · A rejected straight seam still leaves other explanations. We did not inspect real plants.

Find ThresholdLaw in the [paired statements](../../../sunflower-gaps/common/SunflowerGaps.terms).

[Original replay](../../results/original69.txt) · [Earlier check](../../../sunflower-gaps/check.py)

With your shell in same-gaps, run `python3 -B compare.py 69`.

SHA-256 covers compact ASCII JSON pairs with LF, request then answer, in the original order.

`1e5d1b76d6e118aa0a356bb926c5d09b41747bd39dff02dee6491ce8f59f1185`
