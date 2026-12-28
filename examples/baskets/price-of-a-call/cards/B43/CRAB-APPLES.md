# B43 · Same score, different orders

[Edit](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Desk](../../index.html) · [Proof map](../../../same-score/MAP.md) · [Record](../../results/rows43.json)

## Do equal approval totals mean the same orders passed?

All pairs of two-line, two-rival tables at every pair of caps from 0–2, plus Blue and Gold. Every full order.

| Reader | Method |
|---|---|
| [Python](../../timing.py) | Run each permutation on both supplied sheets. Compare decisions and search for the first direction of lost support. |
| [Rust](../../../same-score/rust/compare.rs) | Build the earliest witness at each set of preceding rivals and weight sets by factorial counts. |

**Shared inputs** · Labels aligned across sheets, exact comparison flags and the special broad quote.

**Match** · 16,854 queries · 5 invalid. Two builds · queries in both orders · changed reply located.

Blue and Gold each accept 348 of 720 orders. Twenty-four work only on Blue and another 24 only on Gold.

Changing reply 721 in memory must identify its position. The original answer is `348,24,24,324 | 120,0,0,0 120,0,0,0 84,12,12,12 24,12,12,72 0,0,0,120 0,0,0,120 | switch 2 12 4,5,1,2,3,6 | switch 2 17 2,6,1,3,4,5`.

**Boundary** · Equal totals need not preserve the people or histories affected. The pinning of identities is an independent premise.

Find JointLaw in the [paired statements](../../../same-score/common/SameScore.terms).

[Original replay](../../results/original43.txt) · [Earlier check](../../../same-score/check.py)

From the price-of-a-call folder, run `python3 -B timing.py 43`.

SHA-256 covers compact ASCII JSON pairs with LF, request then answer, in the original order.

`141441fb48ff189da348356575da3d96718d1540b21d41a6694193e1526b439a`
