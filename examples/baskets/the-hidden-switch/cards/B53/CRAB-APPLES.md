# B53 · The ledger number

[Edit](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Desk](../../index.html) · [Proof map](../../../ledger-number/MAP.md) · [Record](../../results/rows53.json)

## Which page is it after the total is known?

Every capacity vector of length 1–5 with entries 0–2, plus the example from 23 cases. Every valid page and its inverse within scope.

| Reader | Method |
|---|---|
| [Python](../../counts.py) | List all allowed adjacent transfers with the final zero. Filter and index in lexicographic order. |
| [Rust](../../../ledger-number/catalog.rs) | Count completions of suffixes by remaining budget. Descend directly into the page or sum earlier blocks. |

**Shared inputs** · Same canonical transfer coordinates and page order. Position numbering starts at zero.

**Match** · 9,841 queries · 5 invalid. Two builds · queries in both orders · changed reply located.

In the 35-ledger book, global page 29 becomes local page 9 when the total is six.

Changing reply 9788 in memory must identify its position. The original answer is `page 10 4 9 2,0,0,0,0`.

**Boundary** · A local ID needs the same group total and ordering on both sides.

Find PageLaw in the [paired statements](../../../ledger-number/common/LedgerNumber.terms).

[Original replay](../../results/original53.txt) · [Earlier check](../../../ledger-number/check.py)

With your shell in the-hidden-switch, run `python3 -B counts.py 53`.

SHA-256 covers compact ASCII JSON pairs with LF, request then answer, in the original order.

`1a5271ddb7c60234ab9e486fc6c438dea6faf9241b2b7f6be05f630da8e68f0a`
