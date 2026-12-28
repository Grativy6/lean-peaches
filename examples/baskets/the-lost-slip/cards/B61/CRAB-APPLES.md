# B61 · Two at the till

[Edit](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Desk](../../index.html) · [Proof map](../../../two-at-the-till/MAP.md) · [Record](../../results/rows61.json)

## Can two yes answers expose everyone?

Every total and pair on 2–10 lines. All path ranks and the first missed rank through eight lines.

| Reader | Method |
|---|---|
| [Python](../../compare.py) | List every order in lexical order. Group by the two visible answers. |
| [Rust](../../../two-at-the-till/till.rs) | Count by price using a polynomial, then trace a chosen rank backward. |

**Shared inputs** · One group, consecutive rates and a public total.

**Match** · 26,817 queries · 5 invalid. Two builds · queries in both orders · changed reply located.

At 42 all four patterns occur for rates 6 and 7. Yes on both singles out 1100001.

Changing reply 7385 in memory must identify its position. The original answer is `1:0011110 3:01????? 3:10????? 1:1100001`.

**Boundary** · One revealing answer pair need not determine all possible orders.

Find AtSevenLaw in the [paired statements](../../../two-at-the-till/common/TwoAtTheTill.terms).

[Original replay](../../results/original61.txt) · [Earlier check](../../../two-at-the-till/check.py)

With your shell in the-lost-slip, run `python3 -B compare.py 61`.

SHA-256 covers compact ASCII JSON pairs with LF, request then answer, in the original order.

`c1a2b8ddd05eb2b4762386c116683922f266ae8a268b530fab501445d173c2e6`
