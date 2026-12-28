# B64 · The callback

[Edit](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Desk](../../index.html) · [Proof map](../../../the-callback/MAP.md) · [Record](../../results/rows64.json)

## Which questions resolve a held delivery?

All arrivals, increasing queries of up to two positions and every reply. All 128 subsets and 65,536 label tables.

| Reader | Method |
|---|---|
| [Python](../../compare.py) | Generate arrivals by changing each pair. Group by the visible answers. |
| [Rust](../../../the-callback/call.rs) | Scan candidate words, separate pairs and count successful queries. |

**Shared inputs** · Fixed order catalogue and reliable sender replies.

**Match** · 91,269 queries · 5 invalid. Two builds · queries in both orders · changed reply located.

Exactly 24 four-label tables resolve every one of the 112 held deliveries.

Changing reply 71839 in memory must identify its position. The original answer is `112`.

**Boundary** · Decoding authority depends on who can answer and whether the reply is reliable.

Find DeliveryLaw in the [paired statements](../../../the-callback/common/TheCallback.terms).

[Original replay](../../results/original64.txt) · [Earlier check](../../../the-callback/check.py)

With your shell in before-the-mail, run `python3 -B compare.py 64`.

SHA-256 covers compact ASCII JSON pairs with LF, request then answer, in the original order.

`389da10818819bf6e01aa2d7488a4a632c521363bec2dfc6a53ca073bfbab959`
