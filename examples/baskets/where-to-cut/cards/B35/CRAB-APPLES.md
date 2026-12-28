# B35 · Every quote is essential

[Edit](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Desk](../../index.html) · [Proof map](../../../all-essential/MAP.md) · [Record](../../results/rows35.json)

## Can changing deletion order leave a larger working copy?

Grids to 3 lines and 3 quotes, all caps through width, three larger cases. Seven invalid requests.

| Reader | Method |
|---|---|
| [Python](../../invoices.py) | Compute the acceptable subsets first. Enumerate every deletion order, then audit the retained witnesses. |
| [Rust](../../../all-essential/rust/orders.rs) | Accumulate counts over states of untouched and removed quotes. For specified orders update sole-match counts incrementally. |

**Shared inputs** · Same list order and view cap. Quote IDs start at 1 while the empty view has mask 0.

**Match** · 5,999 queries · 7 invalid. Two builds · queries in both orders · changed reply located.

Of 24 deletion orders in the four-quote example, 8 finish with three quotes and 16 with two.

Changing reply 5308 in memory must identify its position. The original answer is `orders 7:8 12:16`.

**Boundary** · The universal bound and these finite order counts are different claims. The working list can omit identities.

Find DeleteLaw in the [paired statements](../../../all-essential/common/EveryQuote.terms).

[Original replay](../../results/original35.txt) · [Earlier check](../../../all-essential/check.py)

From the where-to-cut folder, run `python3 -B invoices.py 35`.

SHA-256 covers compact ASCII JSON pairs with LF, request then answer, in the original order.

`1b6dcaf9ec2dc641988d9e19567ebab8ccbc348dd9ebc317c96cb183a7b27c9b`
