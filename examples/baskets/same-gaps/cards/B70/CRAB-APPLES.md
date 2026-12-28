# B70 · One bend

[Edit](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Desk](../../index.html) · [Proof map](../../../one-bend/MAP.md) · [Record](../../results/rows70.json)

## How far can two free lines get before we ask them to join?

116 valid tables. Compare size, tie count, shared mask and best union at side 0 and 1.

| Reader | Method |
|---|---|
| [Python](../../compare.py) | Extend triples and combine the resulting sets, including room for a second pair. |
| [Rust](../../../one-bend/lines.rs) | Collect masks with sorted projection windows and maximize their union. |

**Shared inputs** · Shared cells, row labels and line model. Both permit independent lines.

**Match** · 122 queries · 6 invalid. Two builds · queries in both orders · changed reply located.

Seven unit cells fit on two lines. The question of whether the arms meet needs a separate test.

Changing reply 1 in memory must identify its position. A sample from that request is `[[2, 1891, 0, 4], [4, 1, 144115188080052228, 7]]`.

**Boundary** · An upper bound for a bend does not supply a common endpoint. See the companion for a four-cell decision.

Find BottleneckLaw in the [paired statements](../../../one-bend/common/OneBend.terms).

[Original replay](../../results/original70.txt) · [Earlier check](../../../one-bend/check.py)

With your shell in same-gaps, run `python3 -B compare.py 70`.

SHA-256 covers compact ASCII JSON pairs with LF, request then answer, in the original order.

`a7dc58ebed90bcfcb10c7d76aea13420a09dfae132bfada820529ef3444d163c`
