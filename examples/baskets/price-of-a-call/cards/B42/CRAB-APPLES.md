# B42 · The book too big to print

[Edit](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Desk](../../index.html) · [Proof map](../../../too-many-rules/MAP.md) · [Record](../../results/rows42.json)

## Can a reviewer locate one missed rule without printing the full list?

One, two and three blocks with up to four specialists, plus one six-specialist fixture. Every order and missed-page index.

| Reader | Method |
|---|---|
| [Python](../../timing.py) | Enumerate every page and filter against each order. Confirm each isolation witness and its rank. |
| [Rust](../../../too-many-rules/rust/book.rs) | Work directly on the product of block sizes. Derive a page by quotient and remainder. |

**Shared inputs** · Same ordered block membership, broad quote at position 1, page numbers from 0.

**Match** · 45,444 queries · 5 invalid. Two builds · queries in both orders · changed reply located.

Eight rules fit the six-specialist example. One particular order misses four and its first missed rule is page 2.

Changing reply 25459 in memory must identify its position. The original answer is `total 8 missed 4 first 2 2,6,4`.

**Boundary** · The direct enumeration covers the small books tested. Check the original proof for general claims.

Find IndexLaw in the [paired statements](../../../too-many-rules/common/RuleBook.terms).

[Original replay](../../results/original42.txt) · [Earlier check](../../../too-many-rules/check.py)

From the price-of-a-call folder, run `python3 -B timing.py 42`.

SHA-256 covers compact ASCII JSON pairs with LF, request then answer, in the original order.

`2922d8d3825a33d8b23f0a79a9f051f555294de54538f1dc058f056a2c554bf7`
