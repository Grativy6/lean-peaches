# B59 · The price of one bit

[Edit](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Desk](../../index.html) · [Proof map](../../../price-the-bit/MAP.md) · [Record](../../results/rows59.json)

## When are the two heights enough?

All pairs from 0 to 160 and all attainable pairs through height 576. Ask both ways on every tie.

| Reader | Method |
|---|---|
| [Python](../../compare.py) | Construct offices, vary the scale and record their two highest distinct counts. |
| [Rust](../../../price-the-bit/reader.rs) | Bracket the square and triangular indices by binary search. |

**Shared inputs** · H is highest, J next distinct or zero, integral scale.

**Match** · 26,592 queries · 5 invalid. Two builds · queries in both orders · changed reply located.

Eight pairs in this range admit two scales. For 288 and 280, equal frequencies select four. Unequal frequencies select eight.

Changing reply 26126 in memory must identify its position. The original answer is `scale 8`.

**Boundary** · The bit relies on an honest reply from a valid packet.

Find AskLaw in the [paired statements](../../../price-the-bit/common/OneMoreBit.terms).

[Original replay](../../results/original59.txt) · [Earlier check](../../../price-the-bit/check.py)

With your shell in the-lost-slip, run `python3 -B compare.py 59`.

SHA-256 covers compact ASCII JSON pairs with LF, request then answer, in the original order.

`3c08a130fe61e3d7e295258c59bbc421bdff6bd9775f79dd74b03f4a3f234d96`
