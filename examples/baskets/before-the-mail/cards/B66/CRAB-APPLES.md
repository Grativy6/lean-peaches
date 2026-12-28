# B66 · Two extra questions

[Edit](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Desk](../../index.html) · [Proof map](../../../two-extra-questions/MAP.md) · [Record](../../results/rows66.json)

## Do the extra questions restore equal frequencies?

256 deliveries, 224 two-change events and the eight sender bills. Pair 76 has weight two.

| Reader | Method |
|---|---|
| [Python](../../compare.py) | Index question panels by the candidate names. Tabulate the whole request. |
| [Rust](../../../two-extra-questions/ask.rs) | Select the panel from the received wire, then price the sender’s events. |

**Shared inputs** · Same chosen rule and weight model. Replies are private.

**Match** · 493 queries · 5 invalid. Two builds · queries in both orders · changed reply located.

A and H spend 38. The other six spend 36. All eight have the same weighted request counts.

Changing reply 257 in memory must identify its position. The original answer is `0 11111100 2 A - - - -`.

**Boundary** · This tests one schedule. The lower bound comes from the original paired proof.

Find OptimumLaw in the [paired statements](../../../two-extra-questions/common/ThirtyEight.terms).

[Original replay](../../results/original66.txt) · [Earlier check](../../../two-extra-questions/check.py)

With your shell in before-the-mail, run `python3 -B compare.py 66`.

SHA-256 covers compact ASCII JSON pairs with LF, request then answer, in the original order.

`5fc47914d61e154dc5bd781d4b9b4fec265850730b8725c340f3a78340c38227`
