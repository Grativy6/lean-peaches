# B34 · The first lost match

[Edit](CRAB-APPLES.html) · [Print](CRAB-APPLES.pdf) · [Desk](../../index.html) · [Proof map](../../../first-lost-match/MAP.md) · [Record](../../results/rows34.json)

## How small a review can reveal a bad copy?

Every grid to 2 visible lines and 3 quotes with all group partitions and subcopies, plus four larger examples. Seven invalid inputs.

| Reader | Method |
|---|---|
| [Python](../../invoices.py) | Test each original witness against every visible subset combined with every possible hidden group filter. |
| [Rust](../../../first-lost-match/rust/audit.rs) | Project each alternative onto original matches, add one group-separating bit, then find the smallest hitting mask. |

**Shared inputs** · Identical group assumptions, row labels and tie rule. A group filter counts as one new comparison.

**Match** · 3,176 queries · 7 invalid. Two builds · queries in both orders · changed reply located.

Plate, delivery and one hidden check can single out D. Every smaller test in the example still agrees.

Changing reply 3117 in memory must identify its position. The original answer is `loss 3 4 7 | by1 by2 by3 3:7`.

**Boundary** · A possible lost match does not reveal the actual value of a withheld item.

Find PriceLaw in the [paired statements](../../../first-lost-match/common/FirstReview.terms).

[Original replay](../../results/original34.txt) · [Earlier check](../../../first-lost-match/check.py)

From the where-to-cut folder, run `python3 -B invoices.py 34`.

SHA-256 covers compact ASCII JSON pairs with LF, request then answer, in the original order.

`15e20deeee89dcdc943e9532fe72dce600c2842e013e52cb4a2cee5c2e358b1a`
