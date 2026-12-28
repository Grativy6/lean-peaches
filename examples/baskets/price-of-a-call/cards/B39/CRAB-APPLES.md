# B39 · The order is gone

[Edit](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Desk](../../index.html) · [Proof map](../../../log-without-order-r2/MAP.md) · [Record](../../results/rows39.json)

## How many histories fit when only the final list remains?

All proposed endings in the small grid and five-quote fixture. First choices and all retained ranks and inverse lookups.

| Reader | Method |
|---|---|
| [Python](../../timing.py) | Run every permutation and keep successful ones in lexical order. Count their initial choices. |
| [Rust](../../../log-without-order-r2/rust/summary.rs) | Reuse a table indexed by omitted subsets. Count possible next steps and descend into a rank interval. |

**Shared inputs** · Same order of labels and the same terminal-list requirements. The order numbers start at zero.

**Match** · 5,159 queries · 5 invalid. Two builds · queries in both orders · changed reply located.

Of 120 schedules, 25 produce A, B and C at cap one. Five begin with C, twelve with D and eight with E.

Changing reply 4764 in memory must identify its position. The original answer is `ok 25 4 4 | 0,0,5,12,8`.

**Boundary** · Order counts are neither probabilities nor proof of which sequence ran.

Find TotalLaw in the [paired statements](../../../log-without-order-r2/common/ForgottenOrder.terms).

[Original replay](../../results/original39.txt) · [Earlier check](../../../log-without-order-r2/check.py)

From the price-of-a-call folder, run `python3 -B timing.py 39`.

SHA-256 covers compact ASCII JSON pairs with LF, request then answer, in the original order.

`11797541b5ce7799c05560dcf49ae69d3870e9f247462b4a0b1edd1e92bd8e26`
